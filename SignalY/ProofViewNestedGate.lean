import SignalY.ProofViewEventuality

open SignalY.Recovery SignalY.ThreeLatticeSequence SignalY.ProofView.Eventuality

namespace SignalY.ProofView.NestedGate

/-- The second move starts in the exact carrier produced by the first.
    Its source is the first move's held parent, not a reselected candidate. -/
structure Chain {A B : Type} {root : Tracework.Rel A B} {n j k : Nat}
    (s : LockedState A B root (k+(j+n))) (middle : Word (j+n)) (p : Word n) where
  first : ClosedMove (n:=j+n) (k:=k) s middle
  second : ClosedMove (n:=n) (k:=j) (advance (n:=j+n) (k:=k) s) p
  glued : second.witness.val = middle

def joinMoves {A B : Type} {root : Tracework.Rel A B} {n j k : Nat}
    (s : LockedState A B root (k+(j+n))) (middle : Word (j+n)) (p : Word n)
    (first : Option (ClosedMove (n:=j+n) (k:=k) s middle)) :
    Option (Chain (n:=n) (j:=j) (k:=k) s middle p) :=
  match first with
  | none => none
  | some f =>
    if h : encode n (truncate n j middle) = encode n p then
      have h' : truncate n j middle = p := by
        simpa only [recover] using congrArg (decode n) h
      some ⟨f, closeWitness (n:=n) (k:=j) (advance (n:=j+n) (k:=k) s) p
        ⟨middle, f.residueMember, h'⟩, rfl⟩
    else none

theorem join_iff {A B : Type} {root : Tracework.Rel A B} {n j k : Nat}
    (s : LockedState A B root (k+(j+n))) (middle : Word (j+n)) (p : Word n)
    (first : Option (ClosedMove (n:=j+n) (k:=k) s middle)) :
    (joinMoves (n:=n) (j:=j) (k:=k) s middle p first).isSome = true ↔
      first.isSome = true ∧ truncate n j middle = p := by
  cases first with
  | none => simp [joinMoves]
  | some f =>
    by_cases h : encode n (truncate n j middle) = encode n p
    · have h' : truncate n j middle = p := by
        simpa only [recover] using congrArg (decode n) h
      simp [joinMoves, h', Option.isSome]
    · have h' : truncate n j middle ≠ p := fun h' => h (congrArg (encode n) h')
      simp [joinMoves, h, h']

theorem chain_keeps_origin {A B : Type} {root : Tracework.Rel A B} {n j k : Nat}
    (s : LockedState A B root (k+(j+n))) (middle : Word (j+n)) (p : Word n)
    (first : Option (ClosedMove (n:=j+n) (k:=k) s middle))
    (chain : Chain (n:=n) (j:=j) (k:=k) s middle p)
    (h : joinMoves (n:=n) (j:=j) (k:=k) s middle p first = some chain) :
    some chain.first = first ∧
      truncate n j (truncate (j+n) k chain.first.witness.val) = p := by
  have origin : some chain.first = first := by
    cases first with
    | none => simp [joinMoves] at h
    | some f =>
      by_cases hp : encode n (truncate n j middle) = encode n p
      · simp only [joinMoves, dite_eq_left hp, Option.some.injEq] at h
        rw [← h]
      · simp [joinMoves, hp] at h
  refine ⟨origin, ?_⟩
  rw [chain.first.witness.property.2, ← chain.glued]
  exact chain.second.witness.property.2

namespace Drill
private def state := seed 5 202 (1 : Fin 3)
private def first (middle : Word 4) :=
  @recheckMove Nat Nat (target 202 1) 4 1 state middle (decode 5 202)
    (seedMembership 5 202 1 (decode 5 202))
private def pair (m : Word 4) (p : Word 3) :=
  joinMoves (n:=3) (j:=1) (k:=1) state m p (first m)

theorem accepts_actual_handoff :
    (pair (decode 4 40) (decode 3 13)).map
      (fun r => (encode 5 r.first.witness.val, encode 4 r.second.witness.val)) =
        some (202,40) := rfl

theorem rejects_matching_terminal_alias :
    truncate 3 1 (decode 4 67) = decode 3 13 ∧
      pair (decode 4 67) (decode 3 13) = none :=
  ⟨rfl,rfl⟩

theorem rejects_wrong_second_target :
    pair (decode 4 40) (decode 3 14) = none := rfl

open Lean Elab Command in
elab "#audit_nested_gate" : command => do
  for n in [``join_iff, ``chain_keeps_origin, ``accepts_actual_handoff,
      ``rejects_matching_terminal_alias, ``rejects_wrong_second_target] do
    for a in (← collectAxioms n) do
      if ![``propext, ``Classical.choice, ``Quot.sound].contains a then
        throwError m!"nonstandard nested gate axiom in {n}: {a}"
  logInfo "NESTED GATE PASSED: 202 -> 40 -> 13 accepted; 67 rejected even though it too projects to 13; second target 14 rejected."

#audit_nested_gate
end Drill
end SignalY.ProofView.NestedGate
