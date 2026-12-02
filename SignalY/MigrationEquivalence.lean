import SignalY.ThreeLatticeSequence
import SignalY.RelationalTransport
import SignalY.CompressedTransport
open SignalY.Recovery SignalY.RecursiveAffine
namespace SignalY.MigrationEquivalence
 theorem exactStage_preserved (n k : Nat) (s : Word (k+n) → Prop) : SignalY.ThreeLatticeSequence.exactStage n k s = SignalY.AffineProjection.Image n k (Hull s) := by rfl
 theorem carrier_transport_preserved {A B : Type} {n m : Nat} (f : A → Word n) (g : B → Word m) (r : Tracework.Rel A B) : SignalY.CarrierRelation.Transport f g r = SignalY.RelationalTransport.Lift f g r := by rfl
 theorem compressed_transport_preserved (r : Nat → Nat → Prop) : SignalY.CompressedTransport.transport r = SignalY.RelationalTransport.Lift SignalY.CompressedTransport.pack SignalY.CompressedTransport.pack r := by rfl
#print axioms exactStage_preserved
#print axioms carrier_transport_preserved
#print axioms compressed_transport_preserved

end SignalY.MigrationEquivalence
