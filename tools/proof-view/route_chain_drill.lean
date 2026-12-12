import SignalY.ProofViewEventuality

open SignalY.Recovery SignalY.ProofView.Eventuality

namespace SignalY.ProofView.RouteChainDrill
private def origin : RoutePoint (target 202 1) := ⟨5, seed 5 202 1, decode 5 202, rfl⟩
private def to40 : RouteHop origin := (origin.formHop 4 1 rfl true).get (by rfl)
private def to13 : RouteHop to40.destination := (to40.destination.formHop 3 1 rfl true).get (by rfl)
private def to1 : RouteHop to13.destination := (to13.destination.formHop 1 2 rfl true).get (by rfl)
private def directFrom40 : RouteHop to40.destination :=
  (to40.destination.formHop 1 3 rfl true).get (by rfl)
private def firstLeg : RouteTrace origin to40.destination := .append .start to40
private def full : RouteTrace origin to1.destination := .append (.append firstLeg to13) to1
private def shorter : RouteTrace origin directFrom40.destination := .append firstLeg directFrom40

theorem histories_are_distinct :
    full.values = [202,40,13,1] ∧ shorter.values = [202,40,1] ∧
      to1.destination.value = directFrom40.destination.value ∧ full.values ≠ shorter.values :=
  ⟨rfl,rfl,rfl,by decide⟩

theorem missing_middle_retains_prefix_only :
    firstLeg.extend (to40.destination.formHop 3 1 rfl false) = none ∧
      firstLeg.values = [202,40] :=
  ⟨rfl,rfl⟩

open Lean Elab Command in
elab "#audit_route_chain" : command => do
  for n in [``histories_are_distinct, ``missing_middle_retains_prefix_only] do
    for a in (← collectAxioms n) do
      if ![``propext, ``Classical.choice, ``Quot.sound].contains a then
        throwError m!"nonstandard route-chain axiom in {n}: {a}"
  logInfo "ROUTE CHAIN PASSED: both routes end at 1, their histories differ, and a missing middle witness leaves only the checked prefix."
#audit_route_chain
end SignalY.ProofView.RouteChainDrill
