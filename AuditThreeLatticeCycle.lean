import SignalY
open SignalY.Recovery SignalY.RecursiveAffine SignalY.AffineProjection SignalY.CylinderConnection
 def exactStage (n k : Nat) (s : Word (k+n) -> Prop) := Growth.image (truncate n k) (Hull s)
 def residueStage (n k : Nat) (s : Word (k+n) -> Prop) := ResidueImage n k (Hull s)
 theorem cycle (n k : Nat) (s : Word (k+n) -> Prop) (p : Word n) :
    (exactStage n k s p <-> residueStage n k s (encode n p)) /\
    (residueStage n k s (encode n p) <-> Hull (Image n k s) p) := by
  exact And.intro (image_residue n k (Hull s) p) (hull_residue n k s p)
 theorem cycle_closed (n k : Nat) (s : Word (k+n) -> Prop) : Closed (fun p => residueStage n k s (encode n p)) := by
  intro a b ha hb
  exact (hull_residue n k s _).mpr (closed _ a b ((hull_residue n k s a).mp ha) ((hull_residue n k s b).mp hb))
 theorem cycle_repeat (n k j : Nat) (s : Word (j+(k+n)) -> Prop) (p : Word n) :
    residueStage n k (fun q => residueStage (k+n) j s (encode (k+n) q)) (encode n p) <-> Hull (Image n k (Image (k+n) j s)) p := by
  rw [show (fun q => residueStage (k+n) j s (encode (k+n) q)) = Hull (Image (k+n) j s) from funext (fun q => propext (hull_residue (k+n) j s q))]
  exact (hull_residue n k _ p).trans (by rw [show Image n k (Hull (Image (k+n) j s)) = Hull (Image n k (Image (k+n) j s)) from funext (fun x => propext (hull_projection n k _ x))]; exact idempotent _ p)
#print axioms cycle
#print axioms cycle_closed
#print axioms cycle_repeat
