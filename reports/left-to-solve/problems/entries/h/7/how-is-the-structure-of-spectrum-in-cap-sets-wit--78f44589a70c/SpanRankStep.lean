import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Field.Basic

/-! A conditional one-step count, with the already used offsets excluded. -/

open Module
open scoped Classical

noncomputable section

namespace SpanRankStep

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]

def prefixSpan (K : Type*) [Field K] [Module K E] {n : ℕ} (v : Fin n → E) :
    Submodule K E := Submodule.span K (Set.range v)

theorem snoc_rank {n : ℕ} (v : Fin n → E) (x : E) :
    finrank K (prefixSpan K (Fin.snoc v x)) =
      finrank K (prefixSpan K v) + if x ∈ prefixSpan K v then 0 else 1 := by
  classical
  by_cases hx : x ∈ prefixSpan K v
  · simp only [if_pos hx, add_zero]
    unfold prefixSpan
    rw [Fin.range_snoc, Submodule.span_insert_eq_span hx]
  · simp only [if_neg hx]
    unfold prefixSpan
    rw [Fin.range_snoc, Submodule.span_insert, sup_comm]
    exact Submodule.finrank_sup_span_singleton hx

theorem snoc_deficiency {n : ℕ} (v : Fin n → E) (x : E) :
    n + 1 - finrank K (prefixSpan K (Fin.snoc v x)) =
      n - finrank K (prefixSpan K v) + if x ∈ prefixSpan K v then 1 else 0 := by
  classical
  have hr : finrank K (prefixSpan K v) ≤ n := by
    calc
      finrank K (prefixSpan K v) ≤ Fintype.card (Fin n) := finrank_range_le_card (R := K) v
      _ = n := Fintype.card_fin n
  rw [snoc_rank]
  split
  · simp_all; omega
  · simp_all

variable [DecidableEq E]

noncomputable def stalled (A : Submodule K E) (pool used : Finset E) : Finset E := by
  classical
  exact (pool \ used).filter fun x => x ∈ A

theorem stalled_iff {n : ℕ} (v : Fin n → E) (pool used : Finset E) (x : E) :
    x ∈ stalled (prefixSpan K v) pool used ↔
      x ∈ pool \ used ∧
        finrank K (prefixSpan K (Fin.snoc v x)) = finrank K (prefixSpan K v) := by
  classical
  rw [stalled, Finset.mem_filter, snoc_rank]
  by_cases hx : x ∈ prefixSpan K v <;> simp [hx]

omit [FiniteDimensional K E] in
/-- The single-step numerator bound from a sparsity cap at the current rank. -/
theorem stalled_count (A : Submodule K E) (pool used : Finset E) (d C : ℕ)
    (hd : finrank K A ≤ d)
    (hs : ∀ W : Submodule K E, finrank K W ≤ d →
      (pool.filter fun x => x ∈ W).card ≤ C) :
    (stalled A pool used).card ≤ C := by
  classical
  refine (Finset.card_le_card (s := stalled A pool used)
    (t := pool.filter fun x => x ∈ A) ?_).trans (hs A hd)
  intro x hx
  obtain ⟨hm, hA⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hm).1, hA⟩

omit [FiniteDimensional K E] in
/-- For a uniform next draw without replacement, divide by the remaining pool size. -/
theorem stalled_fraction (A : Submodule K E) (pool used : Finset E) (d C : ℕ)
    (hused : used ⊆ pool) (hn : used.card < pool.card) (hd : finrank K A ≤ d)
    (hs : ∀ W : Submodule K E, finrank K W ≤ d →
      (pool.filter fun x => x ∈ W).card ≤ C) :
    ((stalled A pool used).card : ℝ) / ((pool \ used).card : ℝ) ≤
      (C : ℝ) / ((pool.card - used.card : ℕ) : ℝ) := by
  rw [Finset.card_sdiff_of_subset hused]
  exact div_le_div_of_nonneg_right
    (by exact_mod_cast stalled_count A pool used d C hd hs)
    (by exact_mod_cast (Nat.sub_pos_of_lt hn).le)

end SpanRankStep

#print axioms SpanRankStep.snoc_rank
#print axioms SpanRankStep.snoc_deficiency
#print axioms SpanRankStep.stalled_iff
#print axioms SpanRankStep.stalled_count
#print axioms SpanRankStep.stalled_fraction
