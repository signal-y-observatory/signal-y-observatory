import QuotientOffsetPool
import TwoListSpanSampling

/-! Use the distinct quotient pool, not the ambient source count, in the
denominator of the actual conditional stall probability. -/

open Module TwoListSpanSampling
open scoped Classical BigOperators
noncomputable section

namespace ProjectedStallBudget

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]

theorem projected_budget (H : Submodule K E) (S : Finset E) (d L : ℕ) {t : ℝ}
    (ht : 0 < t) (hL : 0 < L)
    (hs : ∀ U : Submodule K E, (S.filter (· ∈ U)).card ≤ finrank K U * L)
    (hroom : ((((finrank K H + 1) * L : ℕ) : ℝ) *
      ((d : ℝ) + 1 + (((d + d + finrank K H) * L : ℕ) : ℝ) * t ^ 7) ≤
        ((S.card - finrank K H * L : ℕ) : ℝ))) :
    let Q := QuotientOffsetPool.pool H.mkQ S
    let C := (d + d + finrank K H) * L
    d < Q.card ∧ (C : ℝ) / ((Q.card - d : ℕ) : ℝ) ≤ 1 / t ^ 7 ∧
      ∀ W : Submodule K (E ⧸ H), finrank K W ≤ d + d →
        (Q.filter (· ∈ W)).card ≤ C := by
  let Q := QuotientOffsetPool.pool H.mkQ S
  let C := (d + d + finrank K H) * L
  let B := (finrank K H + 1) * L
  change d < Q.card ∧ (C : ℝ) / ((Q.card - d : ℕ) : ℝ) ≤ 1 / t ^ 7 ∧ _
  obtain ⟨hP, hsparse⟩ := QuotientOffsetPool.quotient_for_draws H S L d hs
  have hB : (0 : ℝ) < (B : ℝ) := by
    exact_mod_cast (Nat.mul_pos (Nat.succ_pos _) hL)
  have hcast : ((S.card - finrank K H * L : ℕ) : ℝ) ≤ (B : ℝ) * (Q.card : ℝ) := by
    exact_mod_cast hP
  have hcount : (d : ℝ) + 1 + (C : ℝ) * t ^ 7 ≤ (Q.card : ℝ) :=
    le_of_mul_le_mul_left (hroom.trans hcast) hB
  have hnon : 0 ≤ (C : ℝ) * t ^ 7 := by positivity
  have hd : d < Q.card := by
    exact_mod_cast (show (d : ℝ) < (Q.card : ℝ) by linarith)
  have hden : (0 : ℝ) < (Q.card - d : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hd
  refine ⟨hd, (div_le_div_iff₀ hden (pow_pos ht 7)).2 ?_, hsparse⟩
  rw [Nat.cast_sub hd.le, one_mul]
  linarith

theorem conditional_stall (H : Submodule K E) (S : Finset E) (d L : ℕ) {t : ℝ}
    (ht : 0 < t) (hL : 0 < L)
    (hs : ∀ U : Submodule K E, (S.filter (· ∈ U)).card ≤ finrank K U * L)
    (hroom : ((((finrank K H + 1) * L : ℕ) : ℝ) *
      ((d : ℝ) + 1 + (((d + d + finrank K H) * L : ℕ) : ℝ) * t ^ 7) ≤
        ((S.card - finrank K H * L : ℕ) : ℝ)))
    (s : State K (E ⧸ H)) (hu : s.used ⊆ QuotientOffsetPool.pool H.mkQ S)
    (hused : s.used.card ≤ d) (hr : finrank K s.accumulated ≤ d + d) :
    let Q := QuotientOffsetPool.pool H.mkQ S
    ∑ x ∈ SpanRankStep.stalled s.accumulated Q s.used, weight Q s x ≤ 1 / t ^ 7 := by
  let Q := QuotientOffsetPool.pool H.mkQ S
  let C := (d + d + finrank K H) * L
  change ∑ x ∈ SpanRankStep.stalled s.accumulated Q s.used, weight Q s x ≤ _
  obtain ⟨hd, hp, hcap⟩ := projected_budget H S d L ht hL hs hroom
  have hpos : (0 : ℝ) < (Q.card - d : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hd
  have hden : ((Q.card - d : ℕ) : ℝ) ≤ ((Q.card - s.used.card : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_le_sub_left hused Q.card
  exact (conditional_cap Q s (d + d) C hu (hused.trans_lt hd) hr hcap).trans
    ((div_le_div_of_nonneg_left (Nat.cast_nonneg _) hpos hden).trans hp)

#print axioms projected_budget
#print axioms conditional_stall
end ProjectedStallBudget
