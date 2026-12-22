import SurvivingQuotientPool

/-! A sufficient original source count for the post-deletion sampling margin,
retaining the source witnesses and the quotient subspace cap. -/

open Module
open scoped Classical
noncomputable section

namespace SurvivingSamplingMargin

variable {G U K E : Type*} [AddCommGroup G] [Fintype G]
  [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]

set_option maxHeartbeats 1200000 in
theorem sampling_margin (H : Submodule K E) (A : Finset G)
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
      let h := finrank K H
      let Q := QuotientOffsetPool.pool H.mkQ J
      let C := (d + d + h) * L
      d < Q.card ∧ (C : ℝ) / ((Q.card - d : ℕ) : ℝ) ≤ 1 / t ^ 7 ∧
      (∀ W : Submodule K (E ⧸ H), finrank K W ≤ d + d →
        (Q.filter (· ∈ W)).card ≤ (d + d + h) * L) ∧
      ∀ q ∈ Q, q ≠ 0 ∧ ∃ i ∈ J, H.mkQ i = q ∧
        let P := BadFiberSpectralSurvival.survivors A loc R χ (piece i) s
        P ⊆ piece i ∧ m ≤ P.card ∧ ∀ x ∈ P,
          s < ‖FourierRemoval.fourier (BadFiberSpectralSurvival.retained A loc R) (χ x)‖ := by
  obtain ⟨J, hJ, hpool, hcap, hwitness⟩ :=
    SurvivingQuotientPool.pool_after_deletion H A loc R χ I piece m L d
      hs hmpos hdpos hmass hdis hsize hlarge hsparse
  let Q := QuotientOffsetPool.pool H.mkQ J
  let C := (d + d + finrank K H) * L
  let B := (finrank K H + 1) * L
  have hB : (0 : ℝ) < (B : ℝ) := by
    exact_mod_cast (Nat.mul_pos (Nat.succ_pos _) hL)
  have hmul : (B : ℝ) * ((d : ℝ) + 1 + (C : ℝ) * t ^ 7) ≤
      (B : ℝ) * (Q.card : ℝ) := hroom.trans hpool
  have hcount : (d : ℝ) + 1 + (C : ℝ) * t ^ 7 ≤ (Q.card : ℝ) :=
    le_of_mul_le_mul_left hmul hB
  have hnon : 0 ≤ (C : ℝ) * t ^ 7 := by positivity
  have hd : d < Q.card := by
    exact_mod_cast (show (d : ℝ) < (Q.card : ℝ) by linarith)
  have hden : (0 : ℝ) < (Q.card - d : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hd
  have hratio : (C : ℝ) / ((Q.card - d : ℕ) : ℝ) ≤ 1 / t ^ 7 := by
    apply (div_le_div_iff₀ hden (pow_pos ht 7)).2
    rw [Nat.cast_sub hd.le, one_mul]
    linarith
  exact ⟨J, hJ, hd, hratio, hcap, hwitness⟩

#print axioms sampling_margin
end SurvivingSamplingMargin
