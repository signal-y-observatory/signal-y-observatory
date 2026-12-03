import SignalY.AffineStageGrowth
namespace SignalY.AffineHorizon
open SignalY.Recovery SignalY.RecursiveAffine SignalY.AffineLattice SignalY.AffineStageGrowth

theorem least_horizon_exists {n : Nat} (s : Word n → Prop) (b : Nat)
    (hb : Iterate s b = Hull s) :
    ∃ t, t ≤ b ∧ Iterate s t = Hull s ∧ ∀ j, j < t → Iterate s j ≠ Hull s := by
  classical
  induction b with
  | zero =>
    exact ⟨0, Nat.le_refl _, hb, fun j hj => by omega⟩
  | succ b ih =>
    by_cases h : Iterate s b = Hull s
    · obtain ⟨t, ht, he, hm⟩ := ih h
      exact ⟨t, by omega, he, hm⟩
    · refine ⟨b+1, Nat.le_refl _, hb, ?_⟩
      intro j hj he
      exact h (iterate_hull_persistent s j b (by omega) he)

theorem horizon_threshold {n : Nat} (s : Word n → Prop) (t : Nat)
    (ht : Iterate s t = Hull s)
    (hm : ∀ j, j < t → Iterate s j ≠ Hull s) (j : Nat) :
    Iterate s j = Hull s ↔ t ≤ j := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    exact hm j (by omega) h
  · intro h
    exact iterate_hull_persistent s t j h ht

theorem horizon_fixed_iff {n : Nat} (s : Word n → Prop) (t : Nat) :
    Iterate s (t+1) = Iterate s t ↔ Iterate s t = Hull s := by
  constructor
  · intro h
    apply iterate_fixed_hull
    intro x hx
    change Iterate s (t+1) x at hx
    rw [h] at hx
    exact hx
  · intro h
    change Saturate (Iterate s t) = Iterate s t
    rw [h,hull_fixed]

#print axioms least_horizon_exists
#print axioms horizon_threshold
#print axioms horizon_fixed_iff
end SignalY.AffineHorizon
