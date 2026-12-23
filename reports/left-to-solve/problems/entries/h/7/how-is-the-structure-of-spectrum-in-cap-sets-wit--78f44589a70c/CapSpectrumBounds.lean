import SpectrumFourierMoment
import FourierRemoval
import QuotientDensityCeiling
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! Original spectrum estimates (Bateman–Katz, Propositions 3.2 and 3.3).
The normalized Fourier reading is retained, and all diagonal triples are
counted. The chosen threshold is exactly one quarter of density squared. -/
namespace CapSpectrumBounds

open scoped BigOperators Classical ComplexConjugate
open Finset SpectrumFourierMoment FourierRemoval QuotientDensityCeiling

noncomputable section
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

def zeroTriples (A : Finset G) : Finset (Fin 3 → ↥A) :=
  univ.filter fun a => readSum A a=0

/-- The usual cap-set prohibition of three distinct zero-sum points
implies the diagonal formulation in any additive group of exponent
three. One coordinate equality forces the third equality. -/
theorem diagonal_condition (A : Finset G)
    (hthree : ∀ x : G, x+x+x=0)
    (hcap : ∀ a b c : ↥A, (a:G)+(b:G)+(c:G)=0 →
      ¬(a≠b ∧ a≠c ∧ b≠c)) :
    ∀ a b c : ↥A, (a:G)+(b:G)+(c:G)=0 → a=b ∧ b=c := by
  intro a b c h
  have hab (he : a=b) : b=c := by
    subst b
    apply Subtype.ext
    exact add_left_cancel ((hthree (a:G)).trans h.symm)
  have hbc (he : b=c) : a=b := by
    subst c
    apply Subtype.ext
    exact add_right_cancel (add_right_cancel (show (a:G)+(b:G)+(b:G)=(b:G)+(b:G)+(b:G) from h.trans (hthree (b:G)).symm))
  have hac (he : a=c) : a=b := by
    subst c
    apply Subtype.ext
    have hh : (a:G)+(b:G)=(a:G)+(a:G) :=
      add_right_cancel (h.trans (hthree (a:G)).symm)
    exact (add_left_cancel hh).symm
  by_cases h1 : a=b
  · exact ⟨h1,hab h1⟩
  by_cases h2 : b=c
  · exact ⟨hbc h2,h2⟩
  by_cases h3 : a=c
  · exact ⟨hac h3,hab (hac h3)⟩
  exact False.elim (hcap a b c h ⟨h1,h3,h2⟩)

/-- The cap condition excludes distinct elements from every zero-sum
triple. Characteristic three supplies precisely the diagonal triples. -/
theorem diagonal_count (A : Finset G)
    (hthree : ∀ x : G, x+x+x=0)
    (hcap : ∀ a b c : ↥A, (a:G)+(b:G)+(c:G)=0 → a=b ∧ b=c) :
    (zeroTriples A).card = A.card := by
  classical
  rw [← Fintype.card_coe A, ← Finset.card_univ]
  refine Finset.card_bij (fun a _ => a 0) (fun _ _ => mem_univ _) ?_ ?_
  · intro a ha b hb hab
    have hA : a 0=a 1 ∧ a 1=a 2 :=
      hcap _ _ _ (by simpa [zeroTriples, readSum, Fin.sum_univ_three] using (mem_filter.mp ha).2)
    have hB : b 0=b 1 ∧ b 1=b 2 :=
      hcap _ _ _ (by simpa [zeroTriples, readSum, Fin.sum_univ_three] using (mem_filter.mp hb).2)
    funext i
    fin_cases i
    · exact hab
    · exact hA.1.symm.trans (hab.trans hB.1)
    · exact hA.2.symm.trans (hA.1.symm.trans (hab.trans (hB.1.trans hB.2)))
  · intro b _
    refine ⟨fun _ => b, ?_, rfl⟩
    simp [zeroTriples, readSum, Fin.sum_univ_three, hthree]

theorem raw_third_moment (A : Finset G)
    (hthree : ∀ x : G, x+x+x=0)
    (hcap : ∀ a b c : ↥A, (a:G)+(b:G)+(c:G)=0 → a=b ∧ b=c) :
    ∑ χ : AddChar G ℂ, rawFourier A χ ^ 3 = (Fintype.card G:ℂ)*(A.card:ℂ) := by
  classical
  simp_rw [power_sum]
  rw [sum_comm]
  simp_rw [AddChar.sum_apply_eq_ite]
  rw [← sum_filter]
  change (∑ _a ∈ zeroTriples A, (Fintype.card G:ℂ)) = _
  simp [diagonal_count A hthree hcap, mul_comm]

theorem cubic_identity (A : Finset G)
    (hthree : ∀ x : G, x+x+x=0)
    (hcap : ∀ a b c : ↥A, (a:G)+(b:G)+(c:G)=0 → a=b ∧ b=c) :
    ∑ χ : AddChar G ℂ, fourier A χ^3 =
      (A.card:ℂ)/(Fintype.card G:ℂ)^2 := by
  have hG : (Fintype.card G:ℂ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  simp_rw [fourier, ← raw_eq_sum, div_pow]
  rw [← sum_div, raw_third_moment A hthree hcap]
  field_simp

def spectrum (A : Finset G) : Finset (AddChar G ℂ) :=
  (univ.erase 0).filter fun χ => density A ^ 2 / 4 ≤ ‖fourier A χ‖

theorem spectrum_subset (A : Finset G) : spectrum A ⊆ univ.erase 0 :=
  filter_subset _ _

theorem trivial_coeff (A : Finset G) : fourier A 0 = (density A:ℂ) := by
  simp [fourier, density]

/-- The trivial Fourier cube is removed exactly; all other cubes
must carry enough total absolute mass. -/
theorem third_mass (A : Finset G)
    (hthree : ∀ x : G, x+x+x=0)
    (hcap : ∀ a b c : ↥A, (a:G)+(b:G)+(c:G)=0 → a=b ∧ b=c)
    (hρ : 0≤density A)
    (hdiag : density A/(Fintype.card G:ℝ)≤density A^3/2) :
    density A^3/2≤∑ χ ∈ univ.erase 0, ‖fourier A χ‖^3 := by
  have hc := cubic_identity A hthree hcap
  have htot : ∑ χ : AddChar G ℂ, fourier A χ^3 =
      ((density A/(Fintype.card G:ℝ):ℝ):ℂ) := by
    rw [hc]
    push_cast
    unfold density
    push_cast
    have hG : (Fintype.card G:ℂ)≠0 := by exact_mod_cast Fintype.card_ne_zero
    field_simp [hG] <;> ring
  have hsplit := sum_erase_add (univ : Finset (AddChar G ℂ))
    (fun χ => fourier A χ^3) (mem_univ (0 : AddChar G ℂ))
  rw [trivial_coeff, htot] at hsplit
  have hs : ∑ χ ∈ (univ : Finset (AddChar G ℂ)).erase 0, fourier A χ^3 =
      ((density A/(Fintype.card G:ℝ)-density A^3:ℝ):ℂ) := by
    rw [Complex.ofReal_sub, Complex.ofReal_pow]
    exact eq_sub_of_add_eq hsplit
  have hρ3 := pow_nonneg hρ 3
  have hn : density A/(Fintype.card G:ℝ)-density A^3≤0 := by linarith
  calc
    _ ≤ -(density A/(Fintype.card G:ℝ)-density A^3) := by linarith
    _ = ‖((density A/(Fintype.card G:ℝ)-density A^3:ℝ):ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos hn]
    _ = ‖∑ χ ∈ (univ : Finset (AddChar G ℂ)).erase 0, fourier A χ^3‖ := by rw [hs]
    _ ≤ ∑ χ ∈ (univ : Finset (AddChar G ℂ)).erase 0, ‖fourier A χ^3‖ := norm_sum_le _ _
    _ = ∑ χ ∈ (univ : Finset (AddChar G ℂ)).erase 0, ‖fourier A χ‖^3 :=
      sum_congr rfl fun χ _ => norm_pow (fourier A χ) 3

/-- The frequencies removed by the threshold cost at most a quarter of
the density cubed, by the actual Parseval identity. -/
theorem spectrum_mass (A : Finset G)
    (hthree : ∀ x : G, x+x+x=0)
    (hcap : ∀ a b c : ↥A, (a:G)+(b:G)+(c:G)=0 → a=b ∧ b=c)
    (hρ : 0≤density A)
    (hdiag : density A/(Fintype.card G:ℝ)≤density A^3/2) :
    density A^3/4≤∑ χ ∈ spectrum A, ‖fourier A χ‖^3 := by
  let T := (univ : Finset (AddChar G ℂ)).erase 0
  let R := T \ spectrum A
  have hr : ∀ χ ∈ R, ‖fourier A χ‖≤density A^2/4 := by
    intro χ hχ
    have hne := (mem_sdiff.mp hχ).2
    exact le_of_lt (lt_of_not_ge (fun hh => hne (mem_filter.mpr ⟨(mem_sdiff.mp hχ).1,hh⟩)))
  have hR : ∑ χ ∈ R, ‖fourier A χ‖^3 ≤ density A^3/4 := by
    calc
      _ ≤ ∑ χ ∈ R, (density A^2/4)*‖fourier A χ‖^2 := by
        refine sum_le_sum fun χ hχ => ?_
        rw [pow_succ, mul_comm (‖fourier A χ‖^2)]
        exact mul_le_mul_of_nonneg_right (hr χ hχ) (sq_nonneg _)
      _ = (density A^2/4)*(∑ χ ∈ R, ‖fourier A χ‖^2) := by rw [mul_sum]
      _ ≤ (density A^2/4)*(∑ χ : AddChar G ℂ, ‖fourier A χ‖^2) :=
        mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)) (by positivity)
      _ = _ := by rw [set_parseval]; change density A^2/4*density A = _; ring
  have hmass := third_mass A hthree hcap hρ hdiag
  change density A^3/2≤∑ χ ∈ T, ‖fourier A χ‖^3 at hmass
  have hsplit := sum_sdiff (spectrum_subset A) (f := fun χ => ‖fourier A χ‖^3)
  change (∑ χ ∈ R, ‖fourier A χ‖^3)+(∑ χ ∈ spectrum A, ‖fourier A χ‖^3)=
    ∑ χ ∈ T, ‖fourier A χ‖^3 at hsplit
  linarith

/-- The exact spectrum cardinality estimates, with all constants shown. -/
theorem card_upper (A : Finset G) (hρ : 0<density A) :
    ((spectrum A).card:ℝ)≤16/density A^3 := by
  have h : ((spectrum A).card:ℝ)*(density A^2/4)^2≤density A := by
    calc
      _ = ∑ _χ ∈ spectrum A, (density A^2/4)^2 := by simp [nsmul_eq_mul]
      _ ≤ ∑ χ ∈ spectrum A, ‖fourier A χ‖^2 :=
        sum_le_sum fun χ hχ => pow_le_pow_left₀ (by positivity) (mem_filter.mp hχ).2 _
      _ ≤ ∑ χ : AddChar G ℂ, ‖fourier A χ‖^2 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
      _ = _ := set_parseval A
  have hm : (((spectrum A).card:ℝ)*density A^3)*density A≤16*density A := by nlinarith only [h]
  exact (le_div_iff₀ (pow_pos hρ 3)).2 (le_of_mul_le_mul_right hm hρ)

theorem card_lower (A : Finset G) {N K : ℝ} (hN : 0<N) (hK : 0<K)
    (hρ : 0<density A)
    (hmass : density A^3/4≤∑ χ ∈ spectrum A, ‖fourier A χ‖^3)
    (hcap : ∀ χ ∈ spectrum A, ‖fourier A χ‖≤K*density A/N) :
    N^3/(4*K^3)≤((spectrum A).card:ℝ) := by
  have h := hmass.trans (calc
      (∑ χ ∈ spectrum A, ‖fourier A χ‖^3) ≤ ∑ _χ ∈ spectrum A, (K*density A/N)^3 :=
        sum_le_sum fun χ hχ => pow_le_pow_left₀ (norm_nonneg _) (hcap χ hχ) _
      _ = ((spectrum A).card:ℝ)*(K*density A/N)^3 := by simp [nsmul_eq_mul])
  have hc : (N^3/4)*density A^3≤(((spectrum A).card:ℝ)*K^3)*density A^3 := by
    calc
      _ = density A^3/4*N^3 := by ring
      _ ≤ ((spectrum A).card:ℝ)*(K*density A/N)^3*N^3 :=
        mul_le_mul_of_nonneg_right h (pow_nonneg hN.le _)
      _ = _ := by field_simp [hN.ne'] <;> ring
  have h' := le_of_mul_le_mul_right hc (pow_pos hρ 3)
  apply (div_le_iff₀ (by positivity : 0<4*K^3)).2
  nlinarith

theorem upper_scale (A : Finset G) {N ε : ℝ} (hN : 1≤N) (hρ : 0<density A)
    (hrecip : (density A)⁻¹≤N^(1+ε)) :
    ((spectrum A).card:ℝ)≤16*N^(3+3*ε) := by
  have hNn : 0≤N := by linarith
  calc
    _ ≤ 16/density A^3 := card_upper A hρ
    _ = 16*(density A)⁻¹^3 := by rw [inv_pow]; ring
    _ ≤ 16*(N^(1+ε))^3 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (inv_nonneg.mpr hρ.le) hrecip _) (by norm_num)
    _ = _ := by
      rw [← Real.rpow_natCast (N^(1+ε)) 3, ← Real.rpow_mul hNn]
      norm_num <;> ring_nf <;> simp

/-- The quotient density chart uses exactly the ambient coefficient
normalization. -/
theorem quotient_coeff_density {Q : Type*} [AddCommGroup Q] [Fintype Q]
    (A : Finset G) (q : G → Q) (χ : AddChar Q ℂ) :
    coeff A q χ = (∑ v, (cellDensity A q v:ℂ)*χ v)/(Fintype.card Q:ℂ) := by
  have hQ : (Fintype.card Q:ℂ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  have hG : (Fintype.card G:ℂ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  unfold cellDensity
  push_cast
  simp_rw [mul_assoc]
  rw [← mul_sum]
  change coeff A q χ =
    ((Fintype.card Q:ℂ)/(Fintype.card G:ℂ))*
      AffineFiberEnergy.coeff (fun v => (AffineFiberEnergy.fiberSize A q v:ℝ)) χ /
      (Fintype.card Q:ℂ)
  rw [AffineFiberEnergy.coeff_eq_pullback]
  unfold coeff
  field_simp

/-- For any nontrivial quotient character a density ceiling bounds its
coefficient by density times the relative increment. The missing mass
is measured against the ceiling, and the constant part cancels. -/
theorem quotient_mode_cap {Q : Type*} [AddCommGroup Q] [Fintype Q]
    (A : Finset G) (q : G → Q) (η : ℝ)
    (hc : ∀ v, cellDensity A q v≤density A*(1+η))
    (χ : AddChar Q ℂ) (hne : χ≠0) :
    ‖coeff A q χ‖≤density A*η := by
  let D (v : Q) := density A*(1+η)-cellDensity A q v
  have hD (v : Q) : 0≤D v := sub_nonneg.mpr (hc v)
  have hsum : ∑ v, D v = (Fintype.card Q:ℝ)*density A*η := by
    unfold D
    rw [sum_sub_distrib, sum_cellDensity]
    simp [nsmul_eq_mul]
    ring
  have hz : ∑ v : Q, χ v = 0 := (AddChar.sum_eq_zero_iff_ne_zero (ψ := χ)).2 hne
  have hneg : (∑ v, (D v:ℂ)*χ v) = -(∑ v, (cellDensity A q v:ℂ)*χ v) := by
    simp [D, sub_mul, sum_sub_distrib, ← mul_sum, hz]
  have hnorm : ‖∑ v, (D v:ℂ)*χ v‖≤(Fintype.card Q:ℝ)*density A*η := by
    calc
      _ ≤ ∑ v, ‖(D v:ℂ)*χ v‖ := norm_sum_le _ _
      _ = ∑ v, D v := by
        apply sum_congr rfl
        intro v _
        simp [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hD v),
          χ.norm_apply]
      _ = _ := hsum
  have hQp : 0<(Fintype.card Q:ℝ) := by exact_mod_cast Fintype.card_pos
  rw [quotient_coeff_density, norm_div, Complex.norm_natCast]
  apply (div_le_iff₀ hQp).2
  rw [hneg, norm_neg] at hnorm
  simpa [mul_comm, mul_left_comm, mul_assoc] using hnorm

/-- On a quotient whose cells satisfy the original no-increment ceiling,
the same threshold gives the rank-local mode bound, not a bound for
the whole frequency space. -/
theorem quotient_rank_count {Q : Type*} [AddCommGroup Q] [Fintype Q]
    (A : Finset G) (q : G → Q) (P : Finset (AddChar Q ℂ)) (d : ℕ)
    {N ε : ℝ} (hN : 1≤N) (hρ : 0<density A)
    (hrecip : (density A)⁻¹≤N^(1+ε))
    (hP : P⊆univ.erase 0)
    (hlarge : ∀ χ∈P, density A^2/4≤‖coeff A q χ‖)
    (hceiling : ∀ v, cellDensity A q v≤density A*(1+(d:ℝ)/N)) :
    (P.card:ℝ)≤16*(d:ℝ)*N^(1+2*ε) := by
  have hNp : 0<N := by linarith
  have hb := large_mode_count A q ((d:ℝ)/N) hceiling P hP
    (show 0≤density A^2/4 by positivity) hlarge
  have hp : (P.card:ℝ)*density A^2≤16*((d:ℝ)/N) := by
    apply le_of_mul_le_mul_right _ (pow_pos hρ 2)
    nlinarith only [hb]
  calc
    _ ≤ 16*((d:ℝ)/N)/density A^2 := (le_div_iff₀ (pow_pos hρ 2)).2 hp
    _ = 16*(d:ℝ)*(density A)⁻¹^2/N := by field_simp [hNp.ne',hρ.ne'] <;> ring
    _ ≤ 16*(d:ℝ)*(N^(1+ε))^2/N := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (inv_nonneg.mpr hρ.le) hrecip _) (by positivity)) hNp.le
    _ = _ := by
      rw [← Real.rpow_natCast (N^(1+ε)) 2, ← Real.rpow_mul hNp.le]
      have he : (1+ε)*(2:ℝ)=(1+2*ε)+1 := by ring
      norm_num
      rw [he, Real.rpow_add hNp, Real.rpow_one]
      field_simp [hNp.ne']

section Pullback
variable {Q : Type*} [AddCommGroup Q] [Fintype Q]

/-- Surjective quotient readings preserve each distinct frequency label. -/
def pullback (q : G →+ Q) (hq : Function.Surjective q) :
    AddChar Q ℂ ↪ AddChar G ℂ where
  toFun χ := χ.compAddMonoidHom q
  inj' := by
    intro χ ψ h
    ext x
    obtain ⟨g,rfl⟩ := hq x
    exact congrArg (fun f : AddChar G ℂ => f g) h

theorem pullback_coeff (A : Finset G) (q : G →+ Q) (hq : Function.Surjective q)
    (χ : AddChar Q ℂ) :
    fourier A (pullback q hq χ) = coeff A q χ := rfl

def quotientSpectrum (A : Finset G) (q : G →+ Q) (hq : Function.Surjective q) :
    Finset (AddChar Q ℂ) :=
  (univ.erase 0).filter fun χ => pullback q hq χ ∈ spectrum A

/-- Count the ambient frequency addresses actually represented by a
quotient. Their exact membership is tested in the original spectrum. -/
theorem ambient_quotient_rank_count (A : Finset G) (q : G →+ Q)
    (hq : Function.Surjective q) (d : ℕ) {N ε : ℝ}
    (hN : 1≤N) (hρ : 0<density A)
    (hrecip : (density A)⁻¹≤N^(1+ε))
    (hceiling : ∀ v, cellDensity A q v≤density A*(1+(d:ℝ)/N)) :
    (((quotientSpectrum A q hq).map (pullback q hq)).card:ℝ)≤
      16*(d:ℝ)*N^(1+2*ε) := by
  rw [card_map]
  apply quotient_rank_count A q _ d hN hρ hrecip (filter_subset _ _) _ hceiling
  intro χ hχ
  rw [← pullback_coeff A q hq]
  exact (mem_filter.mp (mem_filter.mp hχ).2).2

/-- A rank-one quotient ceiling of 1/N gives the lower spectrum
cardinality with the exact constant 1/4, once each original frequency
is identified by its quotient character. -/
theorem lower_from_rank_one (A : Finset G) {N : ℝ}
    (hN : 0<N) (hρ : 0<density A)
    (hmass : density A^3/4≤∑ χ ∈ spectrum A, ‖fourier A χ‖^3)
    (hcharts : ∀ χ∈spectrum A, ∃ q : G →+ Q, ∃ hq : Function.Surjective q,
      ∃ ψ : AddChar Q ℂ, ψ≠0 ∧ pullback q hq ψ=χ ∧
      (∀ v, cellDensity A q v≤density A*(1+1/N))) :
    N^3/4≤((spectrum A).card:ℝ) := by
  have hupper (χ : AddChar G ℂ) (hχ : χ∈spectrum A) :
      ‖fourier A χ‖≤1*density A/N := by
    obtain ⟨q,hq,ψ,hne,hid,hc⟩ := hcharts χ hχ
    have hmode := quotient_mode_cap A q (1/N) hc ψ hne
    rw [← pullback_coeff A q hq, hid] at hmode
    simpa [div_eq_mul_inv] using hmode
  simpa using card_lower A hN (show (0:ℝ)<1 by norm_num) hρ hmass hupper

end Pullback

#print axioms diagonal_condition
#print axioms diagonal_count
#print axioms cubic_identity
#print axioms spectrum_mass
#print axioms card_upper
#print axioms card_lower
#print axioms upper_scale
#print axioms quotient_mode_cap
#print axioms quotient_rank_count
#print axioms ambient_quotient_rank_count
#print axioms lower_from_rank_one

end
end CapSpectrumBounds
