import SignalY.CarrierCompatibility
namespace SignalY.CarrierCapacity
open SignalY.Recovery SignalY.ExtendedCarrier
 theorem sufficient_width (z : Nat) : z < 3^(z+1) := by
  induction z with
  | zero => decide
  | succ z ih =>
    rw [Nat.pow_succ]
    omega
 theorem arbitrary_identity (z : Nat) : encode (z+1) (carrier (z+1) z) = z := carrier_value _ _ (sufficient_width z)
 theorem arbitrary_configuration (z : Nat) : (SignalY.PeriodicFilling.configuration (encode (z+1) (carrier (z+1) z)) (SignalY.GeneratedSequence.generate (2*z+1))).sum = z := carrier_configuration _ _ (sufficient_width z)
end SignalY.CarrierCapacity