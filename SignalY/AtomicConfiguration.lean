import SignalY.PeriodicSequence
namespace SignalY.AtomicConfiguration
open SignalY.PeriodicFilling SignalY.PeriodicSequence SignalY.ElementCarrier SignalY.Recovery
 def predicted (e : DomainStructure.Element) : List Nat := configuration (DomainStructure.atomicNumber e) sequence
 theorem predicted_population (e : DomainStructure.Element) : (predicted e).sum = DomainStructure.atomicNumber e := by
  have h := e.isLt
  have hb : DomainStructure.atomicNumber e < 121 := by
    unfold DomainStructure.atomicNumber
    omega
  exact population (⟨DomainStructure.atomicNumber e,hb⟩ : Fin 121)
 theorem carrier_population (e : DomainStructure.Element) : (predicted e).sum = encode 5 (elementWord e)+1 := by
  rw [predicted_population,element_atomic]
 theorem predicted_identity (a b : DomainStructure.Element) (h : predicted a = predicted b) : a = b := by
  have hs := congrArg List.sum h
  rw [predicted_population,predicted_population] at hs
  apply Fin.ext
  unfold DomainStructure.atomicNumber at hs
  omega
end SignalY.AtomicConfiguration