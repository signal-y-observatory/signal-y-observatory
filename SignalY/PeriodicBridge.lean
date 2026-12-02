import SignalY.Periodic
import SignalY.ProjectionBoundary
import SignalY.Elements
namespace SignalY.PeriodicBridge
open SignalY.Recovery SignalY.ElementCarrier
 def classify (w : Word 5) : Nat := Periodic.period (encode 5 w + 1)
 theorem period_transport (e : DomainStructure.Element) : classify (elementWord e) = Periodic.period (DomainStructure.atomicNumber e) := by
  unfold classify
  rw [element_atomic]
 theorem group_transport (e : DomainStructure.Element) : Periodic.group (encode 5 (elementWord e) + 1) = Periodic.group (DomainStructure.atomicNumber e) := by rw [element_atomic]
end SignalY.PeriodicBridge