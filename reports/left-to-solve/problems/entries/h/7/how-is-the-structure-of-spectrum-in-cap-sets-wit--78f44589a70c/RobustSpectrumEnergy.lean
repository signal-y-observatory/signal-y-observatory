import TernarySpectrumQuotient
import Mathlib.Analysis.MeanInequalities

/-! Fourth-moment lower bound for every major subset of the original
cap-set spectrum (Bateman–Katz Proposition 4.1). Unit phases retain the
exact Fourier coefficient without changing the underlying addresses.
The weighted fourth moment is bounded by the unweighted ordered
collision count. No symmetry of the subset is required. -/

noncomputable section
open scoped Classical BigOperators ComplexConjugate
open Finset SpectrumFourierMoment

namespace RobustSpectrumEnergy

section Weighted
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

def weightedRaw (P : Finset G) (w : G → ℂ) (χ : AddChar G ℂ) : ℂ :=
  ∑ x : ↥P, w x * χ x

def tupleWeight {m : ℕ} (P : Finset G) (w : G → ℂ) (a : Fin m → ↥P) : ℂ :=
  ∏ i, w (a i)

theorem weightedRaw_eq_sum (P : Finset G) (w : G → ℂ) (χ : AddChar G ℂ) :
    weightedRaw P w χ = ∑ x ∈ P, w x * χ x := by
  unfold weightedRaw
  exact P.sum_attach (fun x => w x * χ x)

theorem weighted_power (P : Finset G) (w : G → ℂ) (χ : AddChar G ℂ) (m : ℕ) :
    weightedRaw P w χ ^ m =
      ∑ a : Fin m → ↥P, tupleWeight P w a * χ (readSum P a) := by
  rw [weightedRaw, Fintype.sum_pow]
  apply sum_congr rfl
  intro a _
  rw [Finset.prod_mul_distrib, tupleWeight, readSum, char_sum]

theorem weighted_negative_power (P : Finset G) (w : G → ℂ) (χ : AddChar G ℂ) (m : ℕ) :
    conj (weightedRaw P w χ) ^ m =
      ∑ a : Fin m → ↥P, conj (tupleWeight P w a) * χ (-readSum P a) := by
  rw [← map_pow, weighted_power, map_sum]
  apply sum_congr rfl
  intro a _
  rw [map_mul, AddChar.map_neg_eq_conj]

def pairWeight {m : ℕ} (P : Finset G) (w : G → ℂ)
    (a : (Fin m → ↥P) × (Fin m → ↥P)) : ℂ :=
  tupleWeight P w a.1 * conj (tupleWeight P w a.2)

theorem weighted_moment_expansion (P : Finset G) (w : G → ℂ) (χ : AddChar G ℂ) (m : ℕ) :
    ((‖weightedRaw P w χ‖^(2*m):ℝ):ℂ) =
      ∑ a : (Fin m → ↥P) × (Fin m → ↥P),
        pairWeight P w a * χ (readSum P a.1-readSum P a.2) := by
  rw [pow_mul, ← Complex.normSq_eq_norm_sq, Complex.ofReal_pow, ← Complex.mul_conj,
    mul_pow, weighted_power, weighted_negative_power, Fintype.sum_prod_type, Finset.sum_mul]
  apply sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro b _
  rw [pairWeight, sub_eq_add_neg, AddChar.map_add_eq_mul]
  ring

/-- Orthogonality retains precisely the original equal-sum tuples. -/
theorem weighted_moment_exact (P : Finset G) (w : G → ℂ) (m : ℕ) :
    ((∑ χ : AddChar G ℂ, ‖weightedRaw P w χ‖^(2*m):ℝ):ℂ) =
      (Fintype.card G:ℂ) * ∑ a ∈ collisions P m, pairWeight P w a := by
  rw [Complex.ofReal_sum]
  simp_rw [weighted_moment_expansion]
  rw [sum_comm]
  simp_rw [← Finset.mul_sum, AddChar.sum_apply_eq_ite, sub_eq_zero, mul_ite, mul_zero]
  rw [← sum_filter]
  unfold collisions
  rw [mul_sum]
  apply sum_congr rfl
  intro a _
  ring

theorem tupleWeight_bound {m : ℕ} (P : Finset G) (w : G → ℂ)
    (hw : ∀ x ∈ P, ‖w x‖≤1) (a : Fin m → ↥P) :
    ‖tupleWeight P w a‖≤1 := by
  rw [tupleWeight, norm_prod]
  exact Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun i _ => hw (a i) (a i).property)

theorem pairWeight_bound {m : ℕ} (P : Finset G) (w : G → ℂ)
    (hw : ∀ x ∈ P, ‖w x‖≤1) (a : (Fin m → ↥P) × (Fin m → ↥P)) :
    ‖pairWeight P w a‖≤1 := by
  rw [pairWeight, norm_mul, Complex.norm_conj]
  exact mul_le_one₀ (tupleWeight_bound P w hw a.1) (norm_nonneg _) (tupleWeight_bound P w hw a.2)

/-- Arbitrary unit phases cannot increase the full collision moment. -/
theorem weighted_moment_bound (P : Finset G) (w : G → ℂ) (m : ℕ)
    (hw : ∀ x ∈ P, ‖w x‖≤1) :
    ∑ χ : AddChar G ℂ, ‖weightedRaw P w χ‖^(2*m)≤
      (Fintype.card G:ℝ)*(collisions P m).card := by
  have hn : 0≤∑ χ : AddChar G ℂ, ‖weightedRaw P w χ‖^(2*m) :=
    sum_nonneg fun _ _ => pow_nonneg (norm_nonneg _) _
  have he := congrArg (fun z : ℂ => ‖z‖) (weighted_moment_exact P w m)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn, norm_mul, Complex.norm_natCast] at he
  rw [he]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∑ a ∈ collisions P m, ‖pairWeight P w a‖ := norm_sum_le _ _
    _ ≤ ∑ _a ∈ collisions P m, (1:ℝ) :=
      sum_le_sum fun a _ => pairWeight_bound P w hw a
    _ = _ := by simp

end Weighted

def phase (z : ℂ) : ℂ := conj z / (‖z‖:ℂ)

theorem phase_norm (z : ℂ) : ‖phase z‖≤1 := by
  rw [phase,norm_div,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _)]
  by_cases h : ‖z‖=0
  · simp [h]
  · rw [div_self h]

theorem phase_mul (z : ℂ) (hz : z≠0) : phase z*z=(‖z‖:ℂ) := by
  unfold phase
  rw [div_mul_eq_mul_div,mul_comm (conj z),Complex.mul_conj,
    Complex.normSq_eq_norm_sq,Complex.ofReal_pow]
  have h : (‖z‖:ℂ)≠0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
  field_simp [h]

section Ternary
open TernarySpectrumQuotient QuotientDensityCeiling FourierRemoval
open QuotientFrequencyChart
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local notation "K" => ZMod 3
variable {ι : Type*} [Fintype ι]
local notation "V" => (ι → K)

theorem frequency_symm (x y : V) : frequency x y = frequency y x := by
  unfold frequency charOf
  change ZMod.stdAddChar (N := 3) (x ⬝ᵥ y) = ZMod.stdAddChar (N := 3) (y ⬝ᵥ x)
  rw [dotProduct_comm]

def sourcePhase (A : Finset V) (x : V) : ℂ := phase (fourier A (frequency x))

theorem source_phase_norm (A : Finset V) (x : V) : ‖sourcePhase A x‖≤1 :=
  phase_norm _

theorem member_large (A : Finset V) (P : Finset V) (hP : P⊆vectorSpectrum A) (x : V) (hx : x∈P) :
    density A^2/4≤‖fourier A (frequency x)‖ := by
  have h := (mem_vectorSpectrum A x).mp (hP hx)
  exact (mem_filter.mp h).2

/-- The phase choice aligns each original coefficient before summing. -/
theorem correlation (A P : Finset V) (hρ : 0<density A) (hP : P⊆vectorSpectrum A) :
    ∑ y ∈ A, weightedRaw P (sourcePhase A) (frequency y) =
      (Fintype.card V:ℂ) * ∑ x ∈ P, (‖fourier A (frequency x)‖:ℂ) := by
  simp_rw [weightedRaw_eq_sum]
  have hs : ∑ y ∈ A, ∑ x ∈ P, sourcePhase A x * frequency y x =
      ∑ y ∈ A, ∑ x ∈ P, sourcePhase A x * frequency x y := by
    apply sum_congr rfl
    intro y _
    apply sum_congr rfl
    intro x _
    rw [frequency_symm y x]
  rw [hs,sum_comm,mul_sum]
  apply sum_congr rfl
  intro x hx
  rw [← mul_sum]
  have hcard : (Fintype.card V:ℂ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  have hraw : ∑ y ∈ A, frequency x y =
      (Fintype.card V:ℂ)*fourier A (frequency x) := by
    unfold fourier
    field_simp [hcard]
  rw [hraw]
  -- Reorder the scalar without changing its original address.
  have hpos : 0<‖fourier A (frequency x)‖ :=
    lt_of_lt_of_le (by positivity) (member_large A P hP x hx)
  have hphase := phase_mul (fourier A (frequency x)) (norm_pos_iff.mp hpos)
  change sourcePhase A x * fourier A (frequency x) = _ at hphase
  -- The left side has the volume factor independent of x.
  calc
    _ = (Fintype.card V:ℂ)*(sourcePhase A x*fourier A (frequency x)) := by ring
    _ = _ := by rw [hphase]

theorem correlation_lower (A P : Finset V) (hρ : 0<density A) (hP : P⊆vectorSpectrum A) :
    (Fintype.card V:ℝ)*(P.card:ℝ)*(density A^2/4) ≤
      ‖∑ y ∈ A, weightedRaw P (sourcePhase A) (frequency y)‖ := by
  rw [correlation A P hρ hP,norm_mul,Complex.norm_natCast,← Complex.ofReal_sum,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sum_nonneg fun _ _ => norm_nonneg _)]
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ = ∑ _x ∈ P, density A^2/4 := by simp [nsmul_eq_mul]
    _ ≤ _ := sum_le_sum fun x hx => member_large A P hP x hx

/-- Hölder on the observed set and the weighted ambient fourth moment
give a lower bound with the correct density normalization. -/
theorem fourth_moment_bridge (A P : Finset V) (hρ : 0<density A) (hP : P⊆vectorSpectrum A) :
    ((Fintype.card V:ℝ)*(P.card:ℝ)*(density A^2/4))^4 ≤
      (A.card:ℝ)^3 * ((Fintype.card V:ℝ)*(collisions P 2).card) := by
  let f : V → ℂ := fun y => weightedRaw P (sourcePhase A) (frequency y)
  have hlow : (Fintype.card V:ℝ)*(P.card:ℝ)*(density A^2/4) ≤ ‖∑ y ∈ A, f y‖ :=
    correlation_lower A P hρ hP
  have hholder := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg
    (s := A) (f := fun y => ‖f y‖) (p := (4:ℝ)) (by norm_num) (fun _ _ => norm_nonneg _)
  have h3 : (4:ℝ)-1=(3:ℕ) := by norm_num
  rw [h3] at hholder
  have h4 : (4:ℝ)=(4:ℕ) := by norm_num
  rw [h4] at hholder
  simp only [Real.rpow_natCast] at hholder
  have hambient : ∑ y ∈ A, ‖f y‖^4 ≤ (Fintype.card V:ℝ)*(collisions P 2).card := by
    calc
      _ ≤ ∑ y : V, ‖f y‖^4 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => pow_nonneg (norm_nonneg _) _)
      _ = ∑ χ : AddChar V ℂ, ‖weightedRaw P (sourcePhase A) χ‖^4 := by
        apply Fintype.sum_equiv frequencyEquiv
        intro y
        rfl
      _ ≤ _ := by
        simpa using weighted_moment_bound P (sourcePhase A) 2 (fun x _ => source_phase_norm A x)
  calc
    _ ≤ ‖∑ y ∈ A, f y‖^4 := pow_le_pow_left₀ (by positivity) hlow _
    _ ≤ (∑ y ∈ A, ‖f y‖)^4 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
    _ ≤ (A.card:ℝ)^3 * ∑ y ∈ A, ‖f y‖^4 := hholder
    _ ≤ _ := mul_le_mul_of_nonneg_left hambient (by positivity)

/-- No loss of addresses, no symmetry assumption, and no new
cardinality assumption about the spectrum. -/
theorem quadruple_lower (A P : Finset V) (hρ : 0<density A) (hP : P⊆vectorSpectrum A) :
    density A^5*(P.card:ℝ)^4/256≤((collisions P 2).card:ℝ) := by
  let N : ℝ := Fintype.card V
  have hN : 0<N := by dsimp [N]; exact_mod_cast Fintype.card_pos
  have hcard : (A.card:ℝ)=density A*N := by
    unfold density N
    field_simp [show (Fintype.card V:ℝ)≠0 by exact_mod_cast Fintype.card_ne_zero]
  have hm := fourth_moment_bridge A P hρ hP
  change (N*(P.card:ℝ)*(density A^2/4))^4 ≤
    (A.card:ℝ)^3*(N*((collisions P 2).card:ℝ)) at hm
  rw [hcard] at hm
  have hscaled : (N^4*density A^3)*(density A^5*(P.card:ℝ)^4/256) ≤
      (N^4*density A^3)*((collisions P 2).card:ℝ) := by
    calc
      _ = (N*(P.card:ℝ)*(density A^2/4))^4 := by ring
      _ ≤ _ := hm
      _ = _ := by ring
  exact le_of_mul_le_mul_left hscaled (by positivity)

theorem major_subset_lower (A P : Finset V) (hρ : 0<density A)
    (hP : P⊆vectorSpectrum A) (hhalf : (vectorSpectrum A).card≤2*P.card) :
    density A^5*((vectorSpectrum A).card:ℝ)^4/4096≤((collisions P 2).card:ℝ) := by
  have hhalf' : ((vectorSpectrum A).card:ℝ)≤2*(P.card:ℝ) := by exact_mod_cast hhalf
  have hpow := pow_le_pow_left₀ (by positivity : 0≤((vectorSpectrum A).card:ℝ)) hhalf' 4
  calc
    _ ≤ density A^5*(2*(P.card:ℝ))^4/4096 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity)) (by norm_num)
    _ = density A^5*(P.card:ℝ)^4/256 := by ring
    _ ≤ _ := quadruple_lower A P hρ hP

theorem source_quadruple_lower (A P : Finset V) {n ε : ℝ} (hn : 0<n)
    (hρ : 0<density A) (hrecip : (density A)⁻¹≤n^(1+ε))
    (hP : P⊆vectorSpectrum A) (hhalf : (vectorSpectrum A).card≤2*P.card) :
    ((vectorSpectrum A).card:ℝ)^4/(4096*n^(5+5*ε))≤((collisions P 2).card:ℝ) := by
  have hp : 0<n^(1+ε) := Real.rpow_pos_of_pos hn _
  have h1 : 1≤density A*n^(1+ε) := by
    have h := mul_le_mul_of_nonneg_left hrecip hρ.le
    rwa [mul_inv_cancel₀ hρ.ne'] at h
  have hpow : (1:ℝ)≤(density A*n^(1+ε))^5 := one_le_pow₀ h1
  rw [mul_pow,← Real.rpow_natCast (n^(1+ε)) 5,← Real.rpow_mul hn.le,
    show (1+ε)*(5:ℕ)=5+5*ε by push_cast; ring] at hpow
  apply (div_le_iff₀ (by positivity : 0<4096*n^(5+5*ε))).2
  calc
    _ = ((vectorSpectrum A).card:ℝ)^4*1 := by ring
    _ ≤ ((vectorSpectrum A).card:ℝ)^4*(density A^5*n^(5+5*ε)) :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = (density A^5*((vectorSpectrum A).card:ℝ)^4/4096)*(4096*n^(5+5*ε)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (major_subset_lower A P hρ hP hhalf) (by positivity)

end Ternary

#print axioms weighted_moment_exact
#print axioms weighted_moment_bound
#print axioms correlation
#print axioms fourth_moment_bridge
#print axioms quadruple_lower
#print axioms major_subset_lower
#print axioms source_quadruple_lower
end RobustSpectrumEnergy
