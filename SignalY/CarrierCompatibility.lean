import SignalY.ExtendedCarrier
namespace SignalY.CarrierCompatibility
open SignalY.Recovery SignalY.ExtendedCarrier SignalY.ElementCarrier
 theorem width_identity (n m z : Nat) (hn : z < 3^n) (hm : z < 3^m) : encode n (carrier n z) = encode m (carrier m z) := by
  rw [carrier_value n z hn,carrier_value m z hm]
 theorem original_bridge (e : DomainStructure.Element) : encode 5 (carrier 5 (DomainStructure.atomicNumber e)) = encode 5 (elementWord e) + 1 := by
  rw [carrier_value]
  · exact (element_atomic e).symm
  · unfold DomainStructure.atomicNumber
    have h := e.isLt
    omega
 theorem width_parent (n k z : Nat) (h : z < 3^n) : truncate n k (carrier (k+n) z) = carrier n z := by
  unfold carrier
  exact truncate_decode n k z
end SignalY.CarrierCompatibility