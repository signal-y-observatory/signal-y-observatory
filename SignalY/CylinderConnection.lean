import SignalY.AffineProjection
namespace SignalY.CylinderConnection
open SignalY.Recovery SignalY.RecursiveAffine SignalY.AffineProjection
 def ResidueImage (n k : Nat) (s : Word (k+n) -> Prop) (r : Nat) : Prop := Exists (fun w => And (s w) (encode (k+n) w % 3^n = r))
 theorem image_residue (n k : Nat) (s : Word (k+n) -> Prop) (p : Word n) : Image n k s p <-> ResidueImage n k s (encode n p) := by
  constructor
  . rintro ⟨w,hw,he⟩
    exact ⟨w,hw,by rw [← connected_parent,he]⟩
  . rintro ⟨w,hw,he⟩
    refine ⟨w,hw,?_⟩
    have h : encode n (truncate n k w) = encode n p := by rw [connected_parent,he]
    have h2 := congrArg (decode n) h
    simpa only [recover] using h2
 theorem hull_residue (n k : Nat) (s : Word (k+n) -> Prop) (p : Word n) : ResidueImage n k (Hull s) (encode n p) <-> Hull (Image n k s) p := (image_residue n k (Hull s) p).symm.trans (hull_projection n k s p)
end SignalY.CylinderConnection