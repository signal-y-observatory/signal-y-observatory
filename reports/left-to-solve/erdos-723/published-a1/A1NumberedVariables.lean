import A1GeometricHandoff
import Std.Tactic.BVDecide.LRAT.Checker

namespace LeftToSolveOrder10.A1NumberedVariables

open A1ArchiveHandoff
open Std.Sat Std.Tactic.BVDecide.LRAT Std.Tactic.BVDecide.LRAT.Internal

/-- Only occupied DIMACS addresses. The two fixed terminal thresholds have
no variables; the archive substitutes their Boolean values. -/
inductive Slot where
  | cell (i : Fin 6) (j : Fin 19)
  | count (i : Fin 6) (j : Fin 19) (k : Fin 6)
      (existsAtEnd : j.val = 18 → k.val < 4)
  | colLex (j : Fin 18) (i : Fin 5)
  | rowLex (i : Fin 5) (j : Fin 18)
  deriving Nonempty

def number : Slot → Nat
  | .cell i j => 100 * (i.val + 1) + j.val + 1
  | .count i j k _ => 721 + 112 * i.val + 6 * j.val + k.val
  | .colLex j i => 1393 + 5 * j.val + i.val
  | .rowLex i j => 1483 + 18 * i.val + j.val

theorem number_bounds (a : Slot) : 0 < number a ∧ number a < 1573 := by
  cases a with
  | cell i j => have := i.isLt; have := j.isLt; simp only [number]; omega
  | count i j k h =>
    have := i.isLt
    have := j.isLt
    have := k.isLt
    simp only [number]
    by_cases hj : j.val = 18
    · have := h hj
      omega
    · omega
  | colLex j i => have := j.isLt; have := i.isLt; simp only [number]; omega
  | rowLex i j => have := i.isLt; have := j.isLt; simp only [number]; omega

private theorem countOffset (j : Fin 19) (k : Fin 6)
    (h : j.val = 18 → k.val < 4) : 6 * j.val + k.val < 112 := by
  have := j.isLt
  have := k.isLt
  by_cases hj : j.val = 18
  · have := h hj; omega
  · omega

theorem number_injective : Function.Injective number := by
  intro a b hab
  cases a with
  | cell i j =>
    cases b with
    | cell i' j' =>
      have := i.isLt
      have := j.isLt
      have := i'.isLt
      have := j'.isLt
      simp only [number] at hab
      obtain rfl : i = i' := Fin.ext (by omega)
      obtain rfl : j = j' := Fin.ext (by omega)
      rfl
    | count i' j' k' h' =>
      have := i.isLt
      have := j.isLt
      have := i'.isLt
      have := j'.isLt
      have := k'.isLt
      have := countOffset j' k' h'
      simp only [number] at hab
      omega
    | colLex j' i' =>
      have := i.isLt
      have := j.isLt
      have := j'.isLt
      have := i'.isLt
      simp only [number] at hab
      omega
    | rowLex i' j' =>
      have := i.isLt
      have := j.isLt
      have := i'.isLt
      have := j'.isLt
      simp only [number] at hab
      omega
  | count i j k h =>
    cases b with
    | cell i' j' =>
      have := i.isLt
      have := j.isLt
      have := k.isLt
      have := countOffset j k h
      have := i'.isLt
      have := j'.isLt
      simp only [number] at hab
      omega
    | count i' j' k' h' =>
      have := i.isLt
      have := j.isLt
      have := k.isLt
      have := countOffset j k h
      have := i'.isLt
      have := j'.isLt
      have := k'.isLt
      have := countOffset j' k' h'
      simp only [number] at hab
      obtain rfl : i = i' := Fin.ext (by omega)
      obtain rfl : j = j' := Fin.ext (by omega)
      obtain rfl : k = k' := Fin.ext (by omega)
      rfl
    | colLex j' i' =>
      have := i.isLt
      have := j.isLt
      have := k.isLt
      have := countOffset j k h
      have := j'.isLt
      have := i'.isLt
      simp only [number] at hab
      omega
    | rowLex i' j' =>
      have := i.isLt
      have := j.isLt
      have := k.isLt
      have := countOffset j k h
      have := i'.isLt
      have := j'.isLt
      simp only [number] at hab
      omega
  | colLex j i =>
    cases b with
    | cell i' j' =>
      have := j.isLt
      have := i.isLt
      have := i'.isLt
      have := j'.isLt
      simp only [number] at hab
      omega
    | count i' j' k' h' =>
      have := j.isLt
      have := i.isLt
      have := i'.isLt
      have := j'.isLt
      have := k'.isLt
      have := countOffset j' k' h'
      simp only [number] at hab
      omega
    | colLex j' i' =>
      have := j.isLt
      have := i.isLt
      have := j'.isLt
      have := i'.isLt
      simp only [number] at hab
      obtain rfl : j = j' := Fin.ext (by omega)
      obtain rfl : i = i' := Fin.ext (by omega)
      rfl
    | rowLex i' j' =>
      have := j.isLt
      have := i.isLt
      have := i'.isLt
      have := j'.isLt
      simp only [number] at hab
      omega
  | rowLex i j =>
    cases b with
    | cell i' j' =>
      have := i.isLt
      have := j.isLt
      have := i'.isLt
      have := j'.isLt
      simp only [number] at hab
      omega
    | count i' j' k' h' =>
      have := i.isLt
      have := j.isLt
      have := i'.isLt
      have := j'.isLt
      have := k'.isLt
      have := countOffset j' k' h'
      simp only [number] at hab
      omega
    | colLex j' i' =>
      have := i.isLt
      have := j.isLt
      have := j'.isLt
      have := i'.isLt
      simp only [number] at hab
      omega
    | rowLex i' j' =>
      have := i.isLt
      have := j.isLt
      have := i'.isLt
      have := j'.isLt
      simp only [number] at hab
      obtain rfl : i = i' := Fin.ext (by omega)
      obtain rfl : j = j' := Fin.ext (by omega)
      rfl

def varOfSlot (s : Slot) : PosFin 1573 := ⟨number s, number_bounds s⟩

theorem variable_injective : Function.Injective varOfSlot := by
  intro a b h
  exact number_injective (congrArg (fun v : PosFin 1573 => v.val) h)

def bit {M : Fin 6 → Fin 19 → Bool} (w : ArchivedClauseWitness M) : Slot → Bool
  | .cell i j => M i j
  | .count i j k _ => w.count i (j.val + 1) (k.val + 1)
  | .colLex j i => w.colLex j (i.val + 1)
  | .rowLex i j => w.rowLex i (j.val + 1)

noncomputable def assignment {M : Fin 6 → Fin 19 → Bool}
    (w : ArchivedClauseWitness M) (v : PosFin 1573) : Bool :=
  bit w (Function.invFun varOfSlot v)

/-- A single SAT assignment realizes the witness at every occupied archive address. -/
theorem assignment_at {M : Fin 6 → Fin 19 → Bool}
    (w : ArchivedClauseWitness M) (s : Slot) :
    assignment w (varOfSlot s) = bit w s := by
  unfold assignment
  rw [Function.leftInverse_invFun variable_injective s]

/-- The numbered negative rectangle clause used by the archive. -/
def rectangleClause (i k : Fin 6) (j l : Fin 19) : CNF.Clause (PosFin 1573) :=
  [(varOfSlot (.cell i j), false), (varOfSlot (.cell i l), false),
   (varOfSlot (.cell k j), false), (varOfSlot (.cell k l), false)]

theorem rectangleClause_sat {M : Fin 6 → Fin 19 → Bool}
    (w : ArchivedClauseWitness M) (i k : Fin 6) (j l : Fin 19)
    (hik : i ≠ k) (hjl : j ≠ l) :
    (rectangleClause i k j l).eval (assignment w) = true := by
  have bad := w.rectangles i k hik j l hjl
  cases h₁ : M i j <;> cases h₂ : M i l <;> cases h₃ : M k j <;> cases h₄ : M k l <;>
    simp_all [rectangleClause, CNF.Clause.eval, assignment_at, bit]

#print axioms rectangleClause_sat

#print axioms assignment_at

end LeftToSolveOrder10.A1NumberedVariables
