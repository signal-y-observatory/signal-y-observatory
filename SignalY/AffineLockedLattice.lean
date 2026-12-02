import SignalY.ThreeLatticeSequence
import SignalY.AffineLattice
import SignalY.FastRecovery
open SignalY.Recovery SignalY.RecursiveAffine SignalY.AffineProjection SignalY.ThreeLatticeSequence
namespace SignalY.AffineLockedLattice
 theorem stage_join (n k : Nat) (s t : Word (k+n) -> Prop) (p : Word n) :
    residueStage n k (fun w => Or (s w) (t w)) (encode n p) <->
    SignalY.AffineLattice.Join (Image n k s) (Image n k t) p := by
  rw [(cycle n k _ p).2]
  unfold SignalY.AffineLattice.Join
  have h : Image n k (fun w => Or (s w) (t w)) = (fun x => Or (Image n k s x) (Image n k t x)) := Growth.join_preserved (truncate n k) s t
  rw [h]
 theorem locked_exact_affine {A B : Type} {root : Tracework.Rel A B} {n k : Nat}
    (s : LockedState A B root (k+n)) (p : Word n) :
    (advance s).relation = root /\ (exactStage n k s.carrier p <-> (advance s).carrier p) /\ ((advance s).carrier p <-> Hull (Image n k s.carrier) p) :=
  And.intro (advance_locked s) (And.intro (cycle n k s.carrier p).1 (advance_alignment s p))
#print axioms stage_join
#print axioms locked_exact_affine
 def signedCode (z : Int) : Nat := if z < 0 then 2*z.natAbs-1 else 2*z.natAbs
 theorem signedCode_injective (a b : Int) (h : signedCode a = signedCode b) : a = b := by
  unfold signedCode at h
  split at h <;> split at h <;> omega
 theorem signed_carrier_recovery (z : Int) :
    encode (SignalY.FastWidth.width (signedCode z)) (SignalY.ExtendedCarrier.carrier (SignalY.FastWidth.width (signedCode z)) (signedCode z)) = signedCode z :=
  SignalY.FastRecovery.exact_recovery _
#print axioms signedCode_injective
#print axioms signed_carrier_recovery
end SignalY.AffineLockedLattice