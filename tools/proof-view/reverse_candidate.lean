import SignalY.ProofViewEventuality

open SignalY.Recovery SignalY.ThreeLatticeSequence SignalY.ProofView.Eventuality

namespace SignalY.ProofView.ReverseCandidate

open Lean Elab Command in
elab "#reverse_candidate_audit" : command => do
  for n in [``recheckMove_iff, ``recheckMove_exact_word] do
    for a in (← collectAxioms n) do
      if ![``propext, ``Classical.choice, ``Quot.sound].contains a then
        throwError m!"nonstandard reverse recheck axiom in {n}: {a}"
  let artifact ← liftIO <| findOLean `SignalY.ProofViewEventuality
  logInfo m!"SYREV|ARTIFACT|{artifact}"

#reverse_candidate_audit

private def input (field : String) : IO Nat := do
  let some raw ← IO.getEnv ("SIGNAL_Y_REV_" ++ field) | throw (IO.userError ("missing " ++ field))
  let some n := raw.toNat? | throw (IO.userError ("invalid " ++ field))
  pure n

def run : IO Unit := do
  let a ← input "A"
  let b ← input "B"
  let i ← input "INDEX"
  let before ← input "WIDTH"
  let after ← input "NEXT"
  let sourceWord ← input "FROM"
  let to ← input "TO"
  let candidate ← input "CANDIDATE"
  if after < 1 || before ≤ after || before > 8 || sourceWord ≥ 3^before ||
      to ≥ 3^after || candidate ≥ 3^before || i < 1 || i > 7 || a ≥ 3^8 then
    throw (IO.userError "move outside the checked ternary bounds")
  if hb : b < 3 then
    let targetB : Fin 3 := ⟨b,hb⟩
    let k := before - after
    let s : LockedState Nat Nat (target a targetB) (k+after) :=
      ⟨target a targetB, rfl, fun w => w = decode (k+after) sourceWord⟩
    let proposed := decode (k+after) candidate
    let p := decode after to
    let hmem : Decidable (s.carrier proposed) := seedMembership (k+after) sourceWord targetB proposed
    IO.println s!"SYREV|CASE|{a}|{b}|{i}|{before}|{after}|{sourceWord}|{to}|{candidate}"
    match @recheckMove Nat Nat (target a targetB) after k s p proposed hmem with
    | some layer => IO.println s!"SYREV|FORMED|{encode (k+after) layer.witness.val}"
    | none =>
      if encode (k+after) proposed != sourceWord then
        IO.println "SYREV|GATED|NOT_RETAINED"
      else
        IO.println "SYREV|GATED|WRONG_PARENT"
    IO.println "SYREV|DONE"
  else throw (IO.userError "invalid held result")

#eval run

end SignalY.ProofView.ReverseCandidate
