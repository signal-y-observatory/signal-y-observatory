import SignalY.ProofViewSignedFiber

open SignalY.Recovery SignalY.ProofView.SignedWindow

namespace SignalY.ProofView.SignedIntake

open Lean Elab Command in
elab "#signed_intake_artifacts" : command => do
  for name in [`SignalY.ProofViewEventuality, `SignalY.ProofViewSignedWindow, `SignalY.ProofViewSignedFiber] do
    let file ← liftIO <| findOLean name
    logInfo m!"SYSIGNED|ARTIFACT|{file}"

#signed_intake_artifacts

private def input (field : String) : IO Int := do
  let some raw ← IO.getEnv ("SIGNAL_Y_SIGNED_" ++ field) | throw (IO.userError ("missing " ++ field))
  let some v := raw.toInt? | throw (IO.userError ("invalid " ++ field))
  pure v

private def emitFiber (held : Parent) : IO Unit := do
  let lower := fromParentBand held ⟨-1, by decide⟩
  let middle := fromParentBand held ⟨0, by decide⟩
  let upper := fromParentBand held ⟨1, by decide⟩
  IO.println s!"SYSIGNED|COMPATIBLE|{lower.val}|{middle.val}|{upper.val}"

def run : IO Unit := do
  let b ← input "PARENT"
  let held : Parent ←
    if h : -40 ≤ b ∧ b ≤ 40 then pure ⟨b,h⟩ else throw (IO.userError "parent out of signed window")
  let mode ← IO.getEnv "SIGNAL_Y_SIGNED_MODE"
  if mode == some "parent" then
    IO.println s!"SYSIGNED|PARENT_ONLY|{b}|{encode 4 (encodeParent held)}"
    emitFiber held
    IO.println "SYSIGNED|GATED|NO_WITNESS"
    IO.println "SYSIGNED|DONE"
    return
  if mode != some "witness" then throw (IO.userError "missing signed intake mode")
  let a ← input "SOURCE"
  let c ← input "CANDIDATE"
  let exactSource : Source ←
    if h : -121 ≤ a ∧ a ≤ 121 then pure ⟨a,h⟩ else throw (IO.userError "source out of signed window")
  let proposed : Source ←
    if h : -121 ≤ c ∧ c ≤ 121 then pure ⟨c,h⟩ else throw (IO.userError "candidate out of signed window")
  IO.println s!"SYSIGNED|CASE|{a}|{b}|{c}"
  IO.println s!"SYSIGNED|CODES|{encode 5 (encodeSource exactSource)}|{encode 4 (encodeParent held)}|{encode 5 (encodeSource proposed)}"
  IO.println s!"SYSIGNED|PARENT|{(projected proposed).val}"
  emitFiber held
  match signedGate exactSource proposed held with
  | some layer => IO.println s!"SYSIGNED|FORMED|{recoverSource layer.witness.val}|{recoverParent (truncate 4 1 layer.witness.val)}"
  | none => IO.println "SYSIGNED|GATED"
  IO.println "SYSIGNED|DONE"

#eval run
end SignalY.ProofView.SignedIntake
