import OriginalSliceEnergy
import Mathlib.FieldTheory.Finiteness

/-! A single nonzero quotient frequency cuts a retained fiber into three
parallel slices. Centering at their common upper density gives a linear
bound on the coefficient, before squaring or normalizing the payoff. -/

open Module FrequencyAnnihilator QuotientFrequencyChart SampledSpanQuotient
open OriginalSliceEnergy
open scoped Classical BigOperators
noncomputable section

namespace OriginalPointwiseFourier

section Estimate

variable {V Q : Type*} [AddCommGroup V] [Fintype V] [AddCommGroup Q] [Fintype Q]

theorem coefficient_cap (A : Finset V) (q : V → Q) (ψ : AddChar Q ℂ)
    (hn : ψ ≠ 0) (M : ℝ) (hcap : ∀ z, QuotientDensityCeiling.cellDensity A q z ≤ M) :
    ‖QuotientDensityCeiling.coeff A q ψ‖ ≤ M - QuotientDensityCeiling.density A := by
  let f := QuotientDensityCeiling.cellDensity A q
  have hQ : (0 : ℝ) < Fintype.card Q := by exact_mod_cast Fintype.card_pos
  have hcQ : (Fintype.card Q : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hcV : (Fintype.card V : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hψ : ∑ z, ψ z = 0 := AddChar.sum_eq_zero_iff_ne_zero.mpr hn
  have he : (∑ z, (f z : ℂ) * ψ z) / (Fintype.card Q : ℂ) =
      QuotientDensityCeiling.coeff A q ψ := by
    unfold f QuotientDensityCeiling.cellDensity QuotientDensityCeiling.coeff
    push_cast
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, ← AffineFiberEnergy.coeff_eq_pullback]
    unfold AffineFiberEnergy.coeff
    field_simp
    push_cast <;> rfl
  have hcenter : (∑ z, ((f z - M : ℝ) : ℂ) * ψ z) = ∑ z, (f z : ℂ) * ψ z := by
    simp only [Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hψ, mul_zero, sub_zero]
  rw [← he, ← hcenter, norm_div, Complex.norm_natCast]
  apply (div_le_iff₀ hQ).2
  calc
    _ ≤ ∑ z, ‖((f z - M : ℝ) : ℂ) * ψ z‖ := norm_sum_le _ _
    _ = ∑ z, (M - f z) := by
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [norm_mul, ψ.norm_apply, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonpos (sub_nonpos.mpr (hcap z))]
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, show (∑ z, f z) =
        (Fintype.card Q : ℝ) * QuotientDensityCeiling.density A from
          QuotientDensityCeiling.sum_cellDensity A q]
      simp [nsmul_eq_mul] <;> ring

end Estimate

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local notation "K" => ZMod 3
variable {ι : Type*} [Fintype ι]
local notation "X" => ι → K

theorem local_codim (H : Submodule K X) (W : Submodule K (X ⧸ H)) :
    finrank K (fineSpace H ⧸ localDir H W) = finrank K W := by
  have hlocal := (localDir H W).finrank_quotient_add_finrank
  have hamb := (sliceDir H W).finrank_quotient_add_finrank
  have hc := ambient_codim H W
  have hbase := LinearMap.BilinForm.finrank_orthogonal
    (dot_nondegenerate (ι := ι)) H
  change finrank K (fineSpace H) = finrank K X - finrank K H at hbase
  have hdir : finrank K (localDir H W) = finrank K (sliceDir H W) :=
    (Submodule.comapSubtypeEquivOfLe (slice_in_fiber H W)).finrank_eq
  have hh := Submodule.finrank_le H
  omega

theorem three_slices (H : Submodule K X) {y : X ⧸ H} (hy : y ≠ 0)
    [Fintype (fineSpace H ⧸ (localDir H (K ∙ y)).toAddSubgroup)] :
    Fintype.card (fineSpace H ⧸ (localDir H (K ∙ y)).toAddSubgroup) = 3 := by
  letI : Fintype (fineSpace H ⧸ localDir H (K ∙ y)) :=
    inferInstanceAs (Fintype (fineSpace H ⧸ (localDir H (K ∙ y)).toAddSubgroup))
  change Fintype.card (fineSpace H ⧸ localDir H (K ∙ y)) = 3
  rw [@Module.card_eq_pow_finrank (ZMod 3), local_codim, finrank_span_singleton hy]
  simp

set_option maxHeartbeats 1000000 in
theorem pointwise_from_original (H B : Submodule K X) (hB : IsCompl B (fineSpace H))
    [Fintype (fineSpace H)] (A : Finset X) (R : Finset B)
    (budget : ℕ) {b τ : ℝ} (hb : 0 ≤ b) (hτ : 0 ≤ τ) (hbudget : finrank K H + 1 ≤ budget)
    (hlo : ∀ u ∈ R, QuotientDensityCeiling.density A * (1 - b) ≤
      RetainedFiberInputs.density (retained H B hB A R u))
    (hno : ∀ N : Submodule K X, finrank K (X ⧸ N) ≤ budget → ∀ x,
      affineDensity A N x ≤ QuotientDensityCeiling.density A *
        (1 + (finrank K (X ⧸ N) : ℝ) * τ)) :
    ∀ (y : X ⧸ H), y ≠ 0 → ∀ u,
      ‖FourierRemoval.fourier (retained H B hB A R u) (label H B hB y)‖ ≤
        QuotientDensityCeiling.density A * (((finrank K H + 1 : ℕ) : ℝ) * τ + b) := by
  intro y hy u
  let W : Submodule K (X ⧸ H) := K ∙ y
  let N := (localDir H W).toAddSubgroup
  letI : Fintype N := Fintype.ofFinite _
  letI : Fintype (fineSpace H ⧸ N) := Fintype.ofFinite _
  have hρ : 0 ≤ QuotientDensityCeiling.density A := by
    unfold QuotientDensityCeiling.density
    positivity
  have hc : finrank K (X ⧸ sliceDir H W) = finrank K H + 1 := by
    rw [ambient_codim, show finrank K W = 1 from finrank_span_singleton hy]
  by_cases hu : u ∈ R
  · obtain ⟨ψ, hψ, he⟩ :=
      chosen_label_descends H B hB W (Submodule.subset_span (Set.mem_singleton y)) hy
    let M := QuotientDensityCeiling.density A *
      (1 + ((finrank K H + 1 : ℕ) : ℝ) * τ)
    have hcells (v : fineSpace H ⧸ N) :
        QuotientDensityCeiling.cellDensity (retained H B hB A R u)
          (QuotientAddGroup.mk' N) v ≤ M := by
      obtain ⟨w, rfl⟩ := QuotientAddGroup.mk_surjective v
      rw [QuotientDensityCeiling.cellDensity_coset]
      letI : Fintype (localDir H W) := inferInstanceAs (Fintype N)
      have hn := hno (sliceDir H W) (by rwa [hc]) (splitting H B hB (u,w))
      rw [hc] at hn
      exact (subfiber_density H B hB A W R u hu w).le.trans hn
    have hf := coefficient_cap (retained H B hB A R u) (QuotientAddGroup.mk' N) ψ hψ M hcells
    rw [← he]
    change ‖QuotientDensityCeiling.coeff (retained H B hB A R u)
      (QuotientAddGroup.mk' N) ψ‖ ≤ _
    refine hf.trans ?_
    have hl := hlo u hu
    change QuotientDensityCeiling.density A * (1 - b) ≤
      QuotientDensityCeiling.density (retained H B hB A R u) at hl
    dsimp only [M]
    linarith only [hl]
  · simpa [retained, hu, FourierRemoval.fourier] using
      (show 0 ≤ QuotientDensityCeiling.density A * (((finrank K H + 1 : ℕ) : ℝ) * τ + b) by
        positivity)

#print axioms coefficient_cap
#print axioms three_slices
#print axioms pointwise_from_original
end OriginalPointwiseFourier
