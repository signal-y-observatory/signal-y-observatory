import SignalY.ProofViewEventuality

open SignalY.Recovery SignalY.ProofView.Eventuality

namespace SignalY.ProofView.AliasDrill

private def locked := seed 5 202 (1 : Fin 3)
private def held := decode 4 40
private def check (a : Nat) :=
  @recheckMove Nat Nat (target 202 1) 4 1 locked held (decode 5 a)
    (seedMembership 5 202 1 (decode 5 a))

theorem same_parent :
    truncate 4 1 (decode 5 121) = held ∧ truncate 4 1 (decode 5 202) = held :=
  ⟨rfl, rfl⟩

theorem alias_refused : check 121 = none := rfl

theorem retained_admitted :
    (check 202).map (fun layer => encode 5 layer.witness.val) = some 202 := rfl

theorem wrong_parent_refused :
    @recheckMove Nat Nat (target 202 1) 4 1 locked (decode 4 41) (decode 5 202)
      (seedMembership 5 202 1 (decode 5 202)) = none := rfl

open Lean Elab Command in
elab "#audit_alias_drill" : command => do
  for n in [``same_parent, ``alias_refused, ``retained_admitted, ``wrong_parent_refused,
      ``recheckMove_iff, ``recheckMove_exact_word] do
    for a in (← collectAxioms n) do
      if ![``propext, ``Classical.choice, ``Quot.sound].contains a then
        throwError m!"nonstandard alias-drill axiom in {n}: {a}"
  logInfo "ALIAS DRILL PASSED: 121 and 202 share parent 40. Only 202 is admitted; wrong parent 41 is rejected."

#audit_alias_drill
end SignalY.ProofView.AliasDrill
