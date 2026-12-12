
import SignalY.ProofViewEventuality

open SignalY.Recovery SignalY.RecursiveAffine SignalY.AffineProjection
open SignalY.ThreeLatticeSequence

namespace SignalY.ProofView.Eventuality

inductive WalkResult {root : Tracework.Rel Nat Nat} (origin : RoutePoint root) where
  | reached (stop : RoutePoint root) (trace : RouteTrace origin stop)
  | withheld (stop : RoutePoint root) (trace : RouteTrace origin stop) (index : Nat)

def walk {root : Tracework.Rel Nat Nat} {origin : RoutePoint root} (withhold : Nat) :
    (fuel index : Nat) → (current : RoutePoint root) → RouteTrace origin current →
      IO (WalkResult origin)
  | fuel, index, current, tape => do
    let width := current.width
    if hw : width ≤ 1 then
      return .reached current tape
    else
      match fuel with
      | 0 => throw <| IO.userError "ran out of steps before the held result"
      | left + 1 =>
        let next := if left = 0 then 1 else width - 1
        let drop := width - next
        have hn : next ≤ width := by dsimp [next]; split <;> omega
        have h : current.width = drop + next := (Nat.sub_add_cancel hn).symm
        let some ⟨point, checked⟩ := tape.extend (current.formHop next drop h (index != withhold))
          | if index == withhold then return .withheld current tape index
            else throw <| IO.userError "the retained witness did not form a layer"
        IO.println s!"SYEVT|STEP|{width}|{next}|{current.value}|{point.value}|SignalY.ProofView.Eventuality.step_from"
        walk withhold left (index+1) point checked

open Lean Elab Command in
elab "#admit_eventuality" : command => do
  for n in [``step_from, ``carry_witness, ``direct_endpoint, ``step_preserves_endpoint,
      ``formMove_iff, ``formMove_none, ``formMove_retains_exact_witness, ``RouteHop.exact_handoff, ``RoutePoint.formHop_missing, ``RouteTrace.last, ``RouteTrace.extend_missing] do
    for a in (← collectAxioms n) do
      if ![``propext, ``Classical.choice, ``Quot.sound].contains a then
        throwError m!"nonstandard eventuality axiom in {n}: {a}"
  let artifact ← liftIO <| findOLean `SignalY.ProofViewEventuality
  logInfo m!"SYEVT|ARTIFACT|{artifact}"
  logInfo "SYEVT|ADMITTED"

#admit_eventuality

def run : IO Unit := do
  let a ← IO.getEnv "SIGNAL_Y_EVENTUAL_WITNESS"
  let z ← IO.getEnv "SIGNAL_Y_EVENTUAL_RESULT"
  let rawBudget ← IO.getEnv "SIGNAL_Y_EVENTUAL_BUDGET"
  let rawWidth ← IO.getEnv "SIGNAL_Y_EVENTUAL_WIDTH"
  let rawWithhold ← IO.getEnv "SIGNAL_Y_EVENTUAL_WITHHOLD"
  let some withhold := (rawWithhold.getD "0").toNat? | throw <| IO.userError "invalid withheld step"
  let some source := a.bind String.toNat? | throw <| IO.userError "invalid retained witness"
  let some b := z.bind String.toNat? | throw <| IO.userError "invalid eventuality"
  let some width := (rawWidth.getD "3").toNat? | throw <| IO.userError "invalid starting width"
  let some budget := (rawBudget.getD "2").toNat? | throw <| IO.userError "invalid step budget"
  if width < 2 || width > 8 then throw <| IO.userError "starting width must be 2-8 trits"
  if withhold > budget then throw <| IO.userError "withheld step exceeds budget"
  if budget < 1 || budget > 7 then throw <| IO.userError "step budget must be 1-7"
  if source ≥ 3^width then throw <| IO.userError "retained witness does not fit starting width"
  if hb : b < 3 then
    let pin : Fin 3 := ⟨b,hb⟩
    IO.println s!"SYEVT|RUN|{source}|{b}|{budget}|{width}"
    let projected := source % 3
    if projected != b then
      IO.println s!"SYEVT|GATED|{projected}"
    else
      let origin : RoutePoint (target source pin) := ⟨width, seed width source pin, decode width source, rfl⟩
      match ← walk withhold budget 1 origin .start with
      | .reached stop tape =>
        let endpoint := stop.value
        if withhold != 0 then throw <| IO.userError "withheld step not on the selected route"
        if tape.values.getLast? != some endpoint then throw <| IO.userError "terminal trace does not match the checked route"
        if endpoint != b then throw <| IO.userError "checked path did not end at the held result"
        IO.println s!"SYEVT|AT|{endpoint}"
      | .withheld _ tape index =>
        let values := String.intercalate "," (tape.values.map toString)
        IO.println s!"SYEVT|WITHHELD|{index}|{values}"
    IO.println "SYEVT|DONE"
  else throw <| IO.userError "eventuality must fit one trit"

#eval run

end SignalY.ProofView.Eventuality
