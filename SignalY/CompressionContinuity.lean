import SignalY.MinimalCarrier
namespace SignalY.CompressionContinuity
open SignalY.Recovery SignalY.ExtendedCarrier SignalY.CarrierCompression
 theorem expand_recover (z k : Nat) : truncate (minimalWidth z) k (carrier (k+minimalWidth z) z) = carrier (minimalWidth z) z := by
  unfold carrier
  exact truncate_decode _ _ _
 theorem replay_compressed (z : Nat) : SignalY.RelationalContinuity.restore (minimalWidth z) (carrier (minimalWidth z) z) = carrier (minimalWidth z) z := SignalY.RelationalContinuity.restore_identity _ _
 theorem recover_number (z : Nat) : encode (minimalWidth z) (SignalY.RelationalContinuity.restore (minimalWidth z) (carrier (minimalWidth z) z)) = z := by
  rw [replay_compressed, compressed_identity]
end SignalY.CompressionContinuity