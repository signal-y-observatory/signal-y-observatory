import SignalY.NiemeierPivotRecovery
import SignalY.CrossAffine
import SignalY.AffineGrowth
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

 theorem affine_third_preserved (a b : Tracework.Affine.P) : Tracework.AffineGrowth.third a b = Tracework.Affine.third a b := by rfl
 theorem affine_closed_preserved (s : Tracework.Affine.P → Prop) : Tracework.AffineGrowth.Closed s = Tracework.Affine.Closed s := by rfl
 theorem affine_hull_preserved (s : Tracework.Affine.P → Prop) : Tracework.AffineGrowth.Hull s = Tracework.Affine.Hull s := by rfl
#print axioms affine_third_preserved
#print axioms affine_closed_preserved
#print axioms affine_hull_preserved
open SignalY.NiemeierGlue in
 theorem inverse_check_preserved (i : Nat) : checkRow i = (List.range 24).all (fun j => ((List.range 24).foldl (fun s k => s + entry gram24 i k * entry inverseRows k j) 0) == (if i=j then 1 else 0)) := by
  unfold checkRow
  rw [original_gram_binding]
#print axioms inverse_check_preserved
end SignalY.MigrationEquivalence
