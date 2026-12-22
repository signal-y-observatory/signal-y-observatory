import SurvivingSourceCount
import RankBoundedOffsetPool

/-! Count distinct nonzero quotient offsets after the bad-fiber deletion,
without equating the number of retained source pieces with the pool size. -/

open Module
open scoped Classical
noncomputable section

namespace SurvivingQuotientPool

variable {G U K E : Type*} [AddCommGroup G] [Fintype G]
  [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]

set_option maxHeartbeats 800000 in
theorem pool_after_deletion (H : Submodule K E) (A : Finset G)
    (loc : G → U) (R : Finset U) (χ : E ↪ AddChar G ℂ)
    (I : Finset E) (piece : E → Finset E) (m L d : ℕ)
    {s δ : ℝ} (hs : 0 < s) (hmpos : 0 < m) (hdpos : 0 < d)
    (hmass : OriginalFiberDeficit.originalDensity
      (BadFiberSpectralSurvival.removed A loc R) ≤ δ)
    (hdis : (I : Set E).PairwiseDisjoint piece)
    (hsize : ∀ i ∈ I, 2 * m ≤ (piece i).card)
    (hlarge : ∀ i ∈ I, ∀ x ∈ piece i, 2 * s ≤ ‖FourierRemoval.fourier A (χ x)‖)
    (hsparse : ∀ W : Submodule K E, H ≤ W → finrank K W ≤ d + d + finrank K H →
      (I.filter (· ∈ W)).card ≤ finrank K W * L) :
    ∃ J ⊆ I,
      let h := finrank K H
      let Q := QuotientOffsetPool.pool H.mkQ J
      ((I.card : ℝ) - δ / ((m : ℝ) * s ^ 2) - ((h * L : ℕ) : ℝ) ≤
        ((((h + 1) * L : ℕ) : ℝ) * (Q.card : ℝ))) ∧
      (∀ W : Submodule K (E ⧸ H), finrank K W ≤ d + d →
        (Q.filter (· ∈ W)).card ≤ (d + d + h) * L) ∧
      ∀ q ∈ Q, q ≠ 0 ∧ ∃ i ∈ J, H.mkQ i = q ∧
        let P := BadFiberSpectralSurvival.survivors A loc R χ (piece i) s
        P ⊆ piece i ∧ m ≤ P.card ∧ ∀ x ∈ P,
          s < ‖FourierRemoval.fourier (BadFiberSpectralSurvival.retained A loc R) (χ x)‖ := by
  obtain ⟨J, hJ, _, hcount, hgood⟩ :=
    SurvivingSourceCount.source_count A loc R χ I piece m hs hmpos hmass hdis hsize hlarge
  let h := finrank K H
  let Q := QuotientOffsetPool.pool H.mkQ J
  let B := (h + 1) * L
  have hJ_sparse (W : Submodule K E) (hHW : H ≤ W)
      (hW : finrank K W ≤ d + d + finrank K H) :
      (J.filter (· ∈ W)).card ≤ finrank K W * L :=
    (Finset.card_le_card (Finset.filter_subset_filter (· ∈ W) hJ)).trans (hsparse W hHW hW)
  obtain ⟨hq, hq_sparse⟩ := RankBoundedOffsetPool.quotient_for_draws H J L d hdpos hJ_sparse
  have hq' : J.card - h * L ≤ B * Q.card := hq
  have hj : J.card ≤ B * Q.card + h * L := by omega
  have hj' : (J.card : ℝ) ≤ (B : ℝ) * (Q.card : ℝ) + ((h * L : ℕ) : ℝ) := by
    exact_mod_cast hj
  refine ⟨J, hJ, ?_, hq_sparse, ?_⟩
  · change (I.card : ℝ) - δ / ((m : ℝ) * s ^ 2) - ((h * L : ℕ) : ℝ) ≤
      (B : ℝ) * (Q.card : ℝ)
    linarith only [hcount, hj']
  · intro q hqmem
    change q ∈ (J.image H.mkQ).erase 0 at hqmem
    obtain ⟨hnz, himage⟩ := Finset.mem_erase.mp hqmem
    obtain ⟨i, hi, he⟩ := Finset.mem_image.mp himage
    exact ⟨hnz, i, hi, he, hgood i hi⟩

#print axioms pool_after_deletion
end SurvivingQuotientPool
