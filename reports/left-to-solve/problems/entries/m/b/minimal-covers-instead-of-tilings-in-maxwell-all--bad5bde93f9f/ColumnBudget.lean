import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SDiff
import Lean.Elab.Tactic.Omega

namespace CoverColumnBudget

variable {I X : Type*} [DecidableEq I]

/-- The original hits do not change; only the accounted-for hits are removed. -/
theorem step_card (H D : Finset I) (q : I) (hq : q ∉ D) :
    (H \ D).card = (H \ insert q D).card + (if q ∈ H then 1 else 0) := by
  rw [Finset.sdiff_insert]
  by_cases h : q ∈ H
  · have hm : q ∈ H \ D := Finset.mem_sdiff.mpr ⟨h, hq⟩
    have hp := Finset.card_pos.mpr (show (H \ D).Nonempty from ⟨q, hm⟩)
    rw [Finset.card_erase_of_mem hm, if_pos h]
    omega
  · have hm : q ∉ H \ D := fun hm => h (Finset.mem_sdiff.mp hm).1
    rw [Finset.erase_eq_of_notMem hm, if_neg h, Nat.add_zero]

/-- Keep only witnesses in columns hit by q, excluding q itself. -/
def nextGroup (hits : X → Finset I) (column : I → X)
    (S : Finset I) (q : I) : Finset I :=
  (S.filter (fun p => q ∈ hits (column p))).erase q

/-- The nested step changes the charged set and the group, not the witness columns. -/
theorem nextGroup_invariant (hits : X → Finset I) (column : I → X)
    (D S : Finset I) (q : I) (r k : ℕ)
    (hq : q ∉ D) (hd : Disjoint S D) (hbudget : D.card + (r + 1) ≤ k)
    (hcols : ∀ p ∈ S, (hits (column p) \ D).card ≤ r + 1) :
    nextGroup hits column S q ⊆ S ∧
    Disjoint (nextGroup hits column S q) (insert q D) ∧
    (insert q D).card + r ≤ k ∧
    ∀ p ∈ nextGroup hits column S q, (hits (column p) \ insert q D).card ≤ r := by
  have hmem (p : I) (hp : p ∈ nextGroup hits column S q) :
      p ≠ q ∧ p ∈ S ∧ q ∈ hits (column p) := by
    unfold nextGroup at hp
    obtain ⟨hne, hf⟩ := Finset.mem_erase.mp hp
    obtain ⟨hs, hh⟩ := Finset.mem_filter.mp hf
    exact ⟨hne, hs, hh⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp
    exact (hmem p hp).2.1
  · apply Finset.disjoint_left.mpr
    intro p hp hin
    obtain ⟨hne, hs, _⟩ := hmem p hp
    rcases Finset.mem_insert.mp hin with he | hm
    · exact hne he
    · exact Finset.disjoint_left.mp hd hs hm
  · rw [Finset.card_insert_of_notMem hq]
    omega
  · intro p hp
    obtain ⟨_, hs, hh⟩ := hmem p hp
    have hstep := step_card (hits (column p)) D q hq
    rw [if_pos hh] at hstep
    have hprev := hcols p hs
    omega

/-- Return to the original group by restoring at most the chosen witness. -/
theorem return_bound (hits : X → Finset I) (column : I → X)
    (S : Finset I) (q : I) (M : ℕ) (h : (nextGroup hits column S q).card ≤ M) :
    (S.filter (fun p => q ∈ hits (column p))).card ≤ M + 1 := by
  let T := S.filter (fun p => q ∈ hits (column p))
  change T.card ≤ M + 1
  change (T.erase q).card ≤ M at h
  by_cases hq : q ∈ T
  · rw [Finset.card_erase_of_mem hq] at h
    omega
  · rw [Finset.erase_eq_of_notMem hq] at h
    omega

-- A new hit changes a column with one remaining polygon to zero.
example : (({0, 1} : Finset ℕ) \ insert 1 ({0} : Finset ℕ)).card = 0 := by decide

-- A polygon that misses the column does not change its remaining count.
example : (({0, 1} : Finset ℕ) \ insert 2 ({0} : Finset ℕ)).card = 1 := by decide

#print axioms step_card
#print axioms nextGroup_invariant
#print axioms return_bound

end CoverColumnBudget
