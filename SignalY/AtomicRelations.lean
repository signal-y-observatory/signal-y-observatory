import SignalY.PeriodicBridge
namespace SignalY.AtomicRelations
open SignalY.Recovery SignalY.ElementCarrier SignalY.PeriodicBridge
 def SamePeriod : Tracework.Rel DomainStructure.Element DomainStructure.Element := fun a b => Periodic.period (DomainStructure.atomicNumber a) = Periodic.period (DomainStructure.atomicNumber b)
 theorem period_relation (a b : DomainStructure.Element) : SamePeriod a b <-> classify (elementWord a) = classify (elementWord b) := by
  unfold SamePeriod
  rw [period_transport,period_transport]
 theorem period_reverse (a b : DomainStructure.Element) : Tracework.rev SamePeriod a b <-> SamePeriod a b := Eq.comm
 theorem period_comp (a b : DomainStructure.Element) : Tracework.comp SamePeriod SamePeriod a b <-> SamePeriod a b := by
  constructor
  . rintro ⟨c,hac,hcb⟩; exact hac.trans hcb
  . intro h; exact ⟨a,rfl,h⟩
 theorem carrier_identity (a b : DomainStructure.Element) : elementWord a = elementWord b <-> a = b := ⟨element_injective a b, fun h => congrArg elementWord h⟩
end SignalY.AtomicRelations