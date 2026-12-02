import Lean
namespace Periodic
def period (z : Nat) : Nat :=
  if z ≤ 2 then 1 else if z ≤ 10 then 2 else if z ≤ 18 then 3 else
  if z ≤ 36 then 4 else if z ≤ 54 then 5 else if z ≤ 86 then 6 else 7
def group (z : Nat) : Option Nat :=
  if z = 1 then some 1 else if z = 2 then some 18 else
  if z ≤ 10 then some (if z ≤ 4 then z-2 else z+8) else
  if z ≤ 18 then some (if z ≤ 12 then z-10 else z) else
  if z ≤ 36 then some (z-18) else if z ≤ 54 then some (z-36) else
  if z ≤ 56 then some (z-54) else if z ≤ 71 then none else
  if z ≤ 86 then some (z-68) else if z ≤ 88 then some (z-86) else
  if z ≤ 103 then none else some (z-100)
abbrev Z := Fin 118
def p (e : Z) := period (e.val+1)
def g (e : Z) := group (e.val+1)
theorem periodRange : ∀ e : Z, 1 ≤ p e ∧ p e ≤ 7 := by decide
local instance (e : Z) : Decidable (match g e with | none => True | some n => 1 ≤ n ∧ n ≤ 18) := by cases g e <;> infer_instance
theorem groupRange : ∀ e : Z, match g e with
  | none => True
  | some n => 1 ≤ n ∧ n ≤ 18 := by decide
theorem hydrogenHelium : p (0 : Z) = p (1 : Z) ∧ g (0 : Z) ≠ g (1 : Z) := by decide
theorem lithiumSodium : g (2 : Z) = g (10 : Z) ∧ p (2 : Z) ≠ p (10 : Z) := by decide
theorem classificationNotIdentity : g (2 : Z) = g (10 : Z) ∧ (2 : Z) ≠ 10 := by decide
def samePeriod (a b : Z) := p a = p b
theorem periodTrans (a b c : Z) : samePeriod a b → samePeriod b c → samePeriod a c :=
  Eq.trans
end Periodic


