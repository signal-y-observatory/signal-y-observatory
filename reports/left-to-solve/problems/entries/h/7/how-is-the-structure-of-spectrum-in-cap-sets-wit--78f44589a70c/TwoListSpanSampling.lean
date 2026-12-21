import SpanRankStep
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp

/-! A fresh pool for each list, with a single span and occurrence count across both. -/
open Module
open scoped BigOperators Classical

noncomputable section

namespace TwoListSpanSampling

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] [DecidableEq E]

structure State (K : Type*) (E : Type*) [Field K] [AddCommGroup E] [Module K E] where
  accumulated : Submodule K E
  used : Finset E
  draws : ℕ

def start : State K E := ⟨⊥, ∅, 0⟩

def advance (s : State K E) (x : E) : State K E :=
  ⟨s.accumulated ⊔ Submodule.span K {x}, insert x s.used, s.draws + 1⟩

def reset (s : State K E) : State K E :=
  { s with used := ∅ }

def remaining (pool : Finset E) (s : State K E) : Finset E := pool \ s.used

def run (s : State K E) (xs : List E) : State K E := xs.foldl advance s

def deficiency (s : State K E) : ℕ := s.draws - finrank K s.accumulated

theorem reset_choices (pool : Finset E) (s : State K E) :
    remaining pool (reset s) = pool := by simp [remaining, reset]

omit [DecidableEq E] in
@[simp] theorem reset_deficiency (s : State K E) :
    deficiency (reset s) = deficiency s := rfl

theorem advance_choices (pool : Finset E) (s : State K E) (x : E) :
    remaining pool (advance s x) = (remaining pool s).erase x := by
  ext y
  simp only [remaining, advance, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]
  exact ⟨fun h => ⟨h.2.1, h.1, h.2.2⟩, fun h => ⟨h.2.1, h.1, h.2.2⟩⟩

theorem run_span (s : State K E) (xs : List E) :
    (run s xs).accumulated = s.accumulated ⊔ Submodule.span K {x | x ∈ xs} := by
  induction xs generalizing s with
  | nil => simp [run]
  | cons x xs ih =>
    change (run (advance s x) xs).accumulated = _
    have hset : {y : E | y ∈ x :: xs} = insert x {y : E | y ∈ xs} := by
      ext y
      simp
    rw [ih, hset, Submodule.span_insert]
    exact sup_assoc _ _ _

theorem run_draws (s : State K E) (xs : List E) :
    (run s xs).draws = s.draws + xs.length := by
  induction xs generalizing s with
  | nil => simp [run]
  | cons x xs ih =>
    change (run (advance s x) xs).draws = _
    rw [ih]
    simp only [advance, List.length_cons]
    omega

theorem two_lists (first second : List E) :
    let s := run (reset (run (start : State K E) first)) second
    s.accumulated = Submodule.span K {x | x ∈ first} ⊔ Submodule.span K {x | x ∈ second}
      ∧ s.draws = first.length + second.length := by
  simp [run_span, run_draws, start, reset]

theorem advance_deficiency [FiniteDimensional K E] (s : State K E) (x : E)
    (h : finrank K s.accumulated ≤ s.draws) :
    deficiency (advance s x) = deficiency s + if x ∈ s.accumulated then 1 else 0 := by
  change s.draws + 1 - finrank K (s.accumulated ⊔ Submodule.span K {x} : Submodule K E) =
    s.draws - finrank K s.accumulated + (if x ∈ s.accumulated then 1 else 0)
  by_cases hx : x ∈ s.accumulated
  · have hl : Submodule.span K {x} ≤ s.accumulated :=
      (Submodule.span_singleton_le_iff_mem x s.accumulated).mpr hx
    rw [sup_eq_left.mpr hl, if_pos hx]
    omega
  · have hh := Submodule.finrank_sup_span_singleton (K := K) hx
    rw [hh, if_neg hx]
    omega

def weight (pool : Finset E) (s : State K E) (x : E) : ℝ :=
  if x ∈ remaining pool s then 1 / ((remaining pool s).card : ℝ) else 0

theorem weight_nonneg (pool : Finset E) (s : State K E) (x : E) :
    0 ≤ weight pool s x := by
  unfold weight
  split
  · exact div_nonneg zero_le_one (Nat.cast_nonneg _)
  · exact le_rfl

theorem weight_support (pool : Finset E) (s : State K E) {x : E}
    (h : weight pool s x ≠ 0) : x ∈ remaining pool s := by
  by_cases hx : x ∈ remaining pool s
  · exact hx
  · exact (h (if_neg hx)).elim

theorem row_normalized (pool : Finset E) (s : State K E)
    (h : (remaining pool s).Nonempty) : ∑ x ∈ remaining pool s, weight pool s x = 1 := by
  calc
    _ = ∑ _x ∈ remaining pool s, (1 : ℝ) / ((remaining pool s).card : ℝ) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      simp [weight, hx]
    _ = _ := by
      have hn : ((remaining pool s).card : ℝ) ≠ 0 := by
        exact_mod_cast Finset.card_ne_zero.mpr h
      simp only [Finset.sum_const, nsmul_eq_mul]
      field_simp

theorem stall_weight (pool : Finset E) (s : State K E) :
    ∑ x ∈ SpanRankStep.stalled s.accumulated pool s.used, weight pool s x =
      ((SpanRankStep.stalled s.accumulated pool s.used).card : ℝ) /
        ((remaining pool s).card : ℝ) := by
  calc
    _ = ∑ _x ∈ SpanRankStep.stalled s.accumulated pool s.used,
        (1 : ℝ) / ((remaining pool s).card : ℝ) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hr : x ∈ remaining pool s := (Finset.mem_filter.mp hx).1
      simp [weight, hr]
    _ = _ := by simp [nsmul_eq_mul, div_eq_mul_inv]

theorem conditional_cap (pool : Finset E) (s : State K E) (d C : ℕ)
    (hu : s.used ⊆ pool) (hn : s.used.card < pool.card) (hd : finrank K s.accumulated ≤ d)
    (hs : ∀ W : Submodule K E, finrank K W ≤ d →
      (pool.filter fun x => x ∈ W).card ≤ C) :
    ∑ x ∈ SpanRankStep.stalled s.accumulated pool s.used, weight pool s x ≤
      (C : ℝ) / ((pool.card - s.used.card : ℕ) : ℝ) := by
  rw [stall_weight]
  exact SpanRankStep.stalled_fraction s.accumulated pool s.used d C hu hn hd hs

end TwoListSpanSampling

#print axioms TwoListSpanSampling.reset_choices
#print axioms TwoListSpanSampling.two_lists
#print axioms TwoListSpanSampling.advance_deficiency
#print axioms TwoListSpanSampling.row_normalized
#print axioms TwoListSpanSampling.conditional_cap
