import SurvivingSamplingMargin
import TwoListSpanSampling

/-! Bound the conditional stall probability in the actual two-list
sampler using only the nonzero offsets that survive deletion. -/

open Module TwoListSpanSampling
open scoped Classical BigOperators
noncomputable section

namespace SurvivingDrawStall

variable {G U K E : Type*} [AddCommGroup G] [Fintype G]
  [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]

set_option maxHeartbeats 1200000 in
theorem stall_after_deletion (H : Submodule K E) (A : Finset G)
    (loc : G → U) (R : Finset U) (χ : E ↪ AddChar G ℂ)
    (I : Finset E) (piece : E → Finset E) (m L d : ℕ)
    {s δ t : ℝ} (ht : 0 < t) (hL : 0 < L) (hs : 0 < s) (hmpos : 0 < m) (hdpos : 0 < d)
    (hmass : OriginalFiberDeficit.originalDensity
      (BadFiberSpectralSurvival.removed A loc R) ≤ δ)
    (hdis : (I : Set E).PairwiseDisjoint piece)
    (hsize : ∀ i ∈ I, 2 * m ≤ (piece i).card)
    (hlarge : ∀ i ∈ I, ∀ x ∈ piece i, 2 * s ≤ ‖FourierRemoval.fourier A (χ x)‖)
    (hsparse : ∀ W : Submodule K E, H ≤ W → finrank K W ≤ d + d + finrank K H →
      (I.filter (· ∈ W)).card ≤ finrank K W * L)
    (hroom : ((((finrank K H + 1) * L : ℕ) : ℝ) *
      ((d : ℝ) + 1 + (((d + d + finrank K H) * L : ℕ) : ℝ) * t ^ 7) ≤
      (I.card : ℝ) - δ / ((m : ℝ) * s ^ 2) - ((finrank K H * L : ℕ) : ℝ))) :
    ∃ J ⊆ I,
      let Q := QuotientOffsetPool.pool H.mkQ J
      d < Q.card ∧
      (((d + d + finrank K H) * L : ℕ) : ℝ) / ((Q.card - d : ℕ) : ℝ) ≤ 1 / t ^ 7 ∧
      (∀ W : Submodule K (E ⧸ H), finrank K W ≤ d + d →
        (Q.filter (· ∈ W)).card ≤ (d + d + finrank K H) * L) ∧
      (∀ st : State K (E ⧸ H), st.used ⊆ Q → st.used.card ≤ d →
        finrank K st.accumulated ≤ d + d →
        ∑ x ∈ SpanRankStep.stalled st.accumulated Q st.used, weight Q st x ≤ 1 / t ^ 7) ∧
      ∀ q ∈ Q, q ≠ 0 ∧ ∃ i ∈ J, H.mkQ i = q ∧
        let P := BadFiberSpectralSurvival.survivors A loc R χ (piece i) s
        P ⊆ piece i ∧ m ≤ P.card ∧ ∀ x ∈ P,
          s < ‖FourierRemoval.fourier (BadFiberSpectralSurvival.retained A loc R) (χ x)‖ := by
  obtain ⟨J, hJ, hd, hratio, hcap, hwitness⟩ :=
    SurvivingSamplingMargin.sampling_margin H A loc R χ I piece m L d
      ht hL hs hmpos hdpos hmass hdis hsize hlarge hsparse hroom
  let Q := QuotientOffsetPool.pool H.mkQ J
  let C := (d + d + finrank K H) * L
  refine ⟨J, hJ, hd, hratio, hcap, ?_, hwitness⟩
  intro st hu hused hrank
  have hd' : d < Q.card := hd
  have hpos : (0 : ℝ) < (Q.card - d : ℕ) := by
    exact_mod_cast Nat.sub_pos_of_lt hd'
  have hden : ((Q.card - d : ℕ) : ℝ) ≤ ((Q.card - st.used.card : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_le_sub_left hused Q.card
  exact (conditional_cap Q st (d + d) C hu (hused.trans_lt hd') hrank hcap).trans
    ((div_le_div_of_nonneg_left (Nat.cast_nonneg _) hpos hden).trans hratio)

#print axioms stall_after_deletion
end SurvivingDrawStall
