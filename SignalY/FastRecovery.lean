import SignalY.FastWidthProof
namespace SignalY.FastRecovery
open SignalY.Recovery SignalY.ExtendedCarrier SignalY.FastWidth SignalY.FastWidthProof
 theorem exact_recovery (z : Nat) : encode (width z) (carrier (width z) z) = z := carrier_value _ _ (sufficient z)
 theorem replay (z : Nat) : SignalY.RelationalContinuity.restore (width z) (carrier (width z) z) = carrier (width z) z := SignalY.RelationalContinuity.restore_identity _ _
 theorem expansion (z k : Nat) : truncate (width z) k (carrier (k+width z) z) = carrier (width z) z := by
  unfold carrier
  exact truncate_decode _ _ _
 theorem population (z : Nat) : (SignalY.PeriodicFilling.configuration (encode (width z) (carrier (width z) z)) (SignalY.GeneratedSequence.generate (2*z+1))).sum = z := carrier_configuration _ _ (sufficient z)
end SignalY.FastRecovery