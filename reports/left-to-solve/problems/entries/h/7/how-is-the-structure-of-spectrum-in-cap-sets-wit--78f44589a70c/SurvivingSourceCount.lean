import OriginalFiberDeficit

/-! Convert the deleted ambient density into a lower bound on the number
of surviving source pieces, before identifying quotient offsets. -/

open scoped Classical
noncomputable section
namespace SurvivingSourceCount

variable {G U V E : Type*} [AddCommGroup G] [Fintype G]

theorem source_count (A : Finset G) (loc : G → U) (R : Finset U)
    (χ : E ↪ AddChar G ℂ) (I : Finset E) (piece : E → Finset E) (m : ℕ)
    {s δ : ℝ} (hs : 0 < s) (hm₀ : 0 < m)
    (hmass : OriginalFiberDeficit.originalDensity
      (BadFiberSpectralSurvival.removed A loc R) ≤ δ)
    (hd : (I : Set E).PairwiseDisjoint piece)
    (hm : ∀ i ∈ I, 2 * m ≤ (piece i).card)
    (hlarge : ∀ i ∈ I, ∀ x ∈ piece i, 2 * s ≤ ‖FourierRemoval.fourier A (χ x)‖) :
    ∃ J ⊆ I,
      ((I \ J).card : ℝ) * (m : ℝ) * s ^ 2 ≤ δ ∧
      (I.card : ℝ) - δ / ((m : ℝ) * s ^ 2) ≤ (J.card : ℝ) ∧
      ∀ i ∈ J, let P := BadFiberSpectralSurvival.survivors A loc R χ (piece i) s
        P ⊆ piece i ∧ m ≤ P.card ∧ ∀ x ∈ P,
          s < ‖FourierRemoval.fourier (BadFiberSpectralSurvival.retained A loc R) (χ x)‖ := by
  obtain ⟨J, hJ, hbad, hgood⟩ := BadFiberSpectralSurvival.survival_budget A loc R χ I piece
    (2 * m) hs hd hm (fun i hi x hx => by simpa [two_mul] using hlarge i hi x hx)
  have hs2 : 0 < s ^ 2 := pow_pos hs 2
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm₀
  have hbad' : ((I \ J).card : ℝ) * ((2 * m : ℕ) : ℝ) ≤ 2 * (δ / s ^ 2) :=
    hbad.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hmass hs2.le) (by norm_num))
  have hg : ((I \ J).card : ℝ) * (m : ℝ) ≤ δ / s ^ 2 := by
    push_cast at hbad'
    linarith only [hbad']
  have hcharge := (le_div_iff₀ hs2).1 hg
  have hlost : ((I \ J).card : ℝ) ≤ δ / ((m : ℝ) * s ^ 2) :=
    (le_div_iff₀ (mul_pos hmR hs2)).2 (by simpa only [mul_assoc] using hcharge)
  have hpartition : ((I \ J).card : ℝ) + (J.card : ℝ) = (I.card : ℝ) := by
    exact_mod_cast (show (I \ J).card + J.card = I.card by
      rw [Finset.card_sdiff_of_subset hJ, Nat.sub_add_cancel (Finset.card_le_card hJ)])
  refine ⟨J, hJ, hcharge, by linarith only [hpartition, hlost], ?_⟩
  intro i hi
  obtain ⟨hsub, hsize, hbound⟩ := hgood i hi
  exact ⟨hsub, by have h := hm i (hJ hi); omega, hbound⟩

/-- Insert the checked density budget for fibers below the relative cutoff. -/
theorem relative_source_count [Fintype U] [Fintype V] (σ : (U × V) ≃ G) (A : Finset G)
    (χ : E ↪ AddChar G ℂ) (I : Finset E) (piece : E → Finset E) (m : ℕ)
    {ε τ s : ℝ} (hρ : 0 < OriginalFiberDeficit.originalDensity A)
    (hε : 0 ≤ ε) (hτ : 0 < τ) (hτ' : τ ≤ 1) (hs : 0 < s) (hm₀ : 0 < m)
    (hcap : ∀ u, DeletedFiberDensity.density σ A u ≤
      OriginalFiberDeficit.originalDensity A * (1 + ε))
    (hd : (I : Set E).PairwiseDisjoint piece) (hm : ∀ i ∈ I, 2 * m ≤ (piece i).card)
    (hlarge : ∀ i ∈ I, ∀ x ∈ piece i, 2 * s ≤ ‖FourierRemoval.fourier A (χ x)‖) :
    let R := OriginalFiberDeficit.kept σ A (OriginalFiberDeficit.originalDensity A * τ)
    let δ := (ε / (ε + τ)) * (OriginalFiberDeficit.originalDensity A * (1 - τ))
    ∃ J ⊆ I,
      ((I \ J).card : ℝ) * (m : ℝ) * s ^ 2 ≤ δ ∧
      (I.card : ℝ) - δ / ((m : ℝ) * s ^ 2) ≤ (J.card : ℝ) ∧
      ∀ i ∈ J, let P := BadFiberSpectralSurvival.survivors A (DeletedFiberDensity.coarse σ) R χ (piece i) s
        P ⊆ piece i ∧ m ≤ P.card ∧ ∀ x ∈ P,
          s < ‖FourierRemoval.fourier
            (BadFiberSpectralSurvival.retained A (DeletedFiberDensity.coarse σ) R) (χ x)‖ := by
  intro R δ
  have h := OriginalFiberDeficit.relative_budget σ A hρ hε hτ hτ' hcap
  exact source_count A (DeletedFiberDensity.coarse σ) R χ I piece m hs hm₀ h.2 hd hm hlarge

#print axioms source_count
#print axioms relative_source_count
end SurvivingSourceCount
