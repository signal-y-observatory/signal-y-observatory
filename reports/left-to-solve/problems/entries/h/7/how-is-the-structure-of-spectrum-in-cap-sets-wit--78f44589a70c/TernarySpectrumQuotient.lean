import FrequencyAnnihilator
import CapSpectrumBounds
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The original frequency addresses are vectors, not arbitrary quotient labels.
For every frequency space W, its annihilator defines the spatial quotient.
The same Fourier coefficient and the exact spectrum membership survive
the passage to that quotient, and its dimension is exactly dim W. -/

noncomputable section
open scoped Classical BigOperators
open Finset FrequencyAnnihilator QuotientFrequencyChart
open CapSpectrumBounds QuotientDensityCeiling FourierRemoval

namespace TernarySpectrumQuotient

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local notation "K" => ZMod 3
variable {ι : Type*} [Fintype ι]
local notation "V" => (ι → K)

def frequency (x : V) : AddChar V ℂ := charOf (dotPair ι x)

theorem frequency_injective : Function.Injective (frequency (ι := ι)) :=
  charOf_injective.comp (dotPair_injective ι)

def frequencyEquiv : V ≃ AddChar V ℂ :=
  Equiv.ofBijective frequency ((Fintype.bijective_iff_injective_and_card _).2
    ⟨frequency_injective, AddChar.card_eq.symm⟩)

@[simp] theorem frequency_zero : frequency (0 : V) = 0 := by
  unfold frequency
  rw [map_zero, charOf_zero]

theorem quotient_rank (W : Submodule K V) :
    Module.finrank K (V ⧸ fineSpace W) = Module.finrank K W := by
  have h := (fineSpace W).finrank_quotient_add_finrank
  have ho := LinearMap.BilinForm.finrank_orthogonal (dot_nondegenerate (ι := ι)) W
  have hw := W.finrank_le
  change Module.finrank K (fineSpace W) = Module.finrank K V - Module.finrank K W at ho
  omega

def descended (W : Submodule K V) (w : W) : (V ⧸ fineSpace W) →ₗ[K] K :=
  (fineSpace W).liftQ (dotPair ι w) (by
    intro x hx
    exact (LinearMap.BilinForm.mem_orthogonal_iff.mp hx) w w.property)

def quotientCharacter (W : Submodule K V) (w : W) : AddChar (V ⧸ fineSpace W) ℂ :=
  charOf (descended W w)

theorem pullback_exact (W : Submodule K V) (w : W) :
    pullback (fineSpace W).mkQ.toAddMonoidHom (fineSpace W).mkQ_surjective
      (quotientCharacter W w) = frequency (w : V) := by
  ext x
  rfl

theorem quotientCharacter_injective (W : Submodule K V) :
    Function.Injective (quotientCharacter W) := by
  intro a b h
  apply Subtype.ext
  apply frequency_injective
  rw [← pullback_exact W a, ← pullback_exact W b, h]

def quotientEquiv (W : Submodule K V) : W ≃ AddChar (V ⧸ fineSpace W) ℂ :=
  Equiv.ofBijective (quotientCharacter W) (by
    apply (Fintype.bijective_iff_injective_and_card _).2
    refine ⟨quotientCharacter_injective W, ?_⟩
    rw [AddChar.card_eq]
    have hW : Fintype.card W = Fintype.card K ^ Module.finrank K W :=
      Module.card_eq_pow_finrank
    have hQ : Fintype.card (V ⧸ fineSpace W) =
      Fintype.card K ^ Module.finrank K (V ⧸ fineSpace W) :=
      Module.card_eq_pow_finrank
    rw [hW,hQ,quotient_rank])

@[simp] theorem quotientCharacter_zero (W : Submodule K V) :
    quotientCharacter W 0 = 0 := by
  ext x
  obtain ⟨a,rfl⟩ := (fineSpace W).mkQ_surjective x
  change frequency (0 : V) a = 1
  rw [frequency_zero]
  rfl

/-- No additional frequency addresses are introduced by the quotient. -/
theorem factors_iff (W : Submodule K V) (x : V) :
    (∃ χ : AddChar (V ⧸ fineSpace W) ℂ,
      pullback (fineSpace W).mkQ.toAddMonoidHom (fineSpace W).mkQ_surjective χ =
        frequency x) ↔ x ∈ W := by
  constructor
  · rintro ⟨χ,hχ⟩
    obtain ⟨w,hw⟩ := (quotientEquiv W).surjective χ
    change quotientCharacter W w = χ at hw
    rw [← hw, pullback_exact] at hχ
    have he := frequency_injective hχ
    rw [← he]
    exact w.property
  · intro hx
    exact ⟨quotientCharacter W ⟨x,hx⟩,pullback_exact W ⟨x,hx⟩⟩

/-- The original vector spectrum is an exact change of labels, not a
new threshold or projection. -/
def vectorSpectrum (A : Finset V) : Finset V :=
  (spectrum A).map frequencyEquiv.symm.toEmbedding

@[simp] theorem mem_vectorSpectrum (A : Finset V) (x : V) :
    x ∈ vectorSpectrum A ↔ frequency x ∈ spectrum A := by
  unfold vectorSpectrum
  simp only [mem_map, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨χ,hχ,hx⟩
    have h := congrArg (frequencyEquiv (ι := ι)) hx
    rw [Equiv.apply_symm_apply] at h
    change χ = frequency x at h
    rwa [← h]
  · intro hx
    exact ⟨frequency x,hx,(frequencyEquiv (ι := ι)).symm_apply_apply x⟩

@[simp] theorem vectorSpectrum_card (A : Finset V) :
    (vectorSpectrum A).card = (spectrum A).card := card_map _

/-- The pullback criterion preserves both original threshold membership
and the restriction to W. -/
theorem quotient_membership (A : Finset V) (W : Submodule K V) (w : W) :
    quotientCharacter W w ∈
      quotientSpectrum A (fineSpace W).mkQ.toAddMonoidHom (fineSpace W).mkQ_surjective
      ↔ (w : V) ∈ vectorSpectrum A := by
  rw [mem_vectorSpectrum]
  unfold quotientSpectrum
  rw [mem_filter,pullback_exact]
  constructor
  · exact And.right
  · intro hw
    refine ⟨mem_erase.mpr ⟨?_,mem_univ _⟩,hw⟩
    intro h
    have hz := quotientCharacter_injective W (h.trans (quotientCharacter_zero W).symm)
    subst w
    have hne := (mem_erase.mp (mem_filter.mp hw).1).1
    exact hne frequency_zero

/-- The intersection with W and the surviving quotient spectrum are in
bijection, even when W intersects its own orthogonal complement. -/
theorem exact_intersection (A : Finset V) (W : Submodule K V) :
    ((quotientSpectrum A (fineSpace W).mkQ.toAddMonoidHom
      (fineSpace W).mkQ_surjective).map (quotientEquiv W).symm.toEmbedding).map
        ⟨Subtype.val, Subtype.val_injective⟩ =
      (vectorSpectrum A).filter (· ∈ W) := by
  ext x
  simp only [mem_map, Equiv.toEmbedding_apply, Function.Embedding.coeFn_mk, mem_filter]
  constructor
  · rintro ⟨w,⟨χ,hχ,h⟩,rfl⟩
    have he := congrArg (quotientEquiv W) h
    rw [Equiv.apply_symm_apply] at he
    change χ = quotientCharacter W w at he
    rw [he,quotient_membership] at hχ
    exact ⟨hχ,w.property⟩
  · rintro ⟨hx,hw⟩
    let w : W := ⟨x,hw⟩
    refine ⟨w,⟨quotientCharacter W w,(quotient_membership A W w).2 hx,?_⟩,rfl⟩
    exact (quotientEquiv W).symm_apply_apply w

theorem intersection_rank_bound (A : Finset V) (W : Submodule K V)
    {N ε : ℝ} (hN : 1≤N) (hρ : 0<density A)
    (hrecip : (density A)⁻¹≤N^(1+ε))
    (hceiling : ∀ v, cellDensity A (fineSpace W).mkQ v ≤
      density A*(1+(Module.finrank K (V ⧸ fineSpace W):ℝ)/N)) :
    (((vectorSpectrum A).filter (· ∈ W)).card:ℝ)≤
      16*(Module.finrank K W:ℝ)*N^(1+2*ε) := by
  rw [← exact_intersection A W, card_map, card_map]
  have h := ambient_quotient_rank_count A (fineSpace W).mkQ.toAddMonoidHom
    (fineSpace W).mkQ_surjective (Module.finrank K W) hN hρ hrecip
    (by
      intro v
      change cellDensity A (fineSpace W).mkQ v ≤ density A*(1+(Module.finrank K W:ℝ)/N)
      rw [← quotient_rank W]
      exact hceiling v)
  simpa only [card_map] using h

/-- The source hypothesis is local to spatial affine quotients of
codimension at most half the ambient dimension. -/
def NoIncrement (A : Finset V) (n : ℕ) : Prop :=
  ∀ H : Submodule K V, 2 * Module.finrank K (V ⧸ H) ≤ n →
    ∀ v, cellDensity A H.mkQ v ≤
      density A * (1 + (Module.finrank K (V ⧸ H):ℝ)/(n:ℝ))

theorem source_rank_bound (A : Finset V) (n : ℕ) (W : Submodule K V)
    {ε : ℝ} (hn : 1≤(n:ℝ)) (hρ : 0<density A)
    (hrecip : (density A)⁻¹≤(n:ℝ)^(1+ε))
    (hinc : NoIncrement A n) (hrank : 2*Module.finrank K W ≤ n) :
    (((vectorSpectrum A).filter (· ∈ W)).card:ℝ)≤
      16*(Module.finrank K W:ℝ)*(n:ℝ)^(1+2*ε) := by
  apply intersection_rank_bound A W hn hρ hrecip
  apply hinc (fineSpace W)
  rwa [quotient_rank]

theorem source_coefficient_cap (A : Finset V) (n : ℕ) (hn : 2≤n)
    (hinc : NoIncrement A n) (x : V) (hx : x≠0) :
    ‖fourier A (frequency x)‖ ≤ density A/(n:ℝ) := by
  let W : Submodule K V := K ∙ x
  let w : W := ⟨x,Submodule.mem_span_singleton_self x⟩
  have hr : Module.finrank K (V ⧸ fineSpace W) = 1 := by
    rw [quotient_rank]
    exact finrank_span_singleton hx
  have hc := hinc (fineSpace W) (by rw [hr]; omega)
  simp only [hr,Nat.cast_one] at hc
  have hne : quotientCharacter W w ≠ 0 := by
    intro h
    have he := quotientCharacter_injective W (h.trans (quotientCharacter_zero W).symm)
    exact hx (congrArg Subtype.val he)
  have hm := quotient_mode_cap A (fineSpace W).mkQ (1/(n:ℝ)) hc (quotientCharacter W w) hne
  have he := pullback_coeff A (fineSpace W).mkQ.toAddMonoidHom
    (fineSpace W).mkQ_surjective (quotientCharacter W w)
  rw [pullback_exact] at he
  change fourier A (frequency x) = coeff A (fineSpace W).mkQ (quotientCharacter W w) at he
  rw [← he] at hm
  simpa [div_eq_mul_inv] using hm

/-- The exact vector spectrum satisfies the three source estimates
under the cap condition, the original affine density ceilings, and
the finite-size diagonal margin. -/
theorem source_bounds (A : Finset V) (n : ℕ) (hn : 2≤n) {ε : ℝ}
    (hρ : 0<density A) (hrecip : (density A)⁻¹≤(n:ℝ)^(1+ε))
    (hcap : ∀ a b c : ↥A, (a:V)+(b:V)+(c:V)=0 →
      ¬(a≠b ∧ a≠c ∧ b≠c))
    (hdiag : density A/(Fintype.card V:ℝ)≤density A^3/2)
    (hinc : NoIncrement A n) :
    (n:ℝ)^3/4≤((vectorSpectrum A).card:ℝ) ∧
    ((vectorSpectrum A).card:ℝ)≤16*(n:ℝ)^(3+3*ε) ∧
    (∀ W : Submodule K V, 2*Module.finrank K W≤n →
      (((vectorSpectrum A).filter (·∈W)).card:ℝ)≤
        16*(Module.finrank K W:ℝ)*(n:ℝ)^(1+2*ε)) := by
  have hn1 : 1≤(n:ℝ) := by exact_mod_cast (show 1≤n by omega)
  have hnp : 0<(n:ℝ) := by linarith
  have hthree (x : V) : x+x+x=0 := by
    ext i
    change x i+x i+x i=0
    calc
      _ = (3:K)*x i := by ring
      _ = 0 := by rw [show (3:K)=0 by decide,zero_mul]
  have hmass := spectrum_mass A hthree (diagonal_condition A hthree hcap) hρ.le hdiag
  have hcoef (χ : AddChar V ℂ) (hχ : χ∈spectrum A) :
      ‖fourier A χ‖≤1*density A/(n:ℝ) := by
    obtain ⟨x,hx⟩ := (frequencyEquiv (ι := ι)).surjective χ
    change frequency x = χ at hx
    have hnz : x≠0 := by
      intro he
      subst x
      rw [frequency_zero] at hx
      exact (mem_erase.mp (mem_filter.mp hχ).1).1 hx.symm
    rw [← hx, one_mul]
    exact source_coefficient_cap A n hn hinc x hnz
  refine ⟨?_,?_,fun W hW => source_rank_bound A n W hn1 hρ hrecip hinc hW⟩
  · rw [vectorSpectrum_card]
    simpa using card_lower A hnp (show (0:ℝ)<1 by norm_num) hρ hmass hcoef
  · rw [vectorSpectrum_card]
    exact upper_scale A hn1 hρ hrecip

#print axioms frequencyEquiv
#print axioms quotient_rank
#print axioms quotientEquiv
#print axioms factors_iff
#print axioms exact_intersection
#print axioms intersection_rank_bound
#print axioms source_rank_bound
#print axioms source_coefficient_cap
#print axioms source_bounds
end TernarySpectrumQuotient
