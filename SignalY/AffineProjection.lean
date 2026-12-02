import SignalY.AffineLattice
namespace SignalY.AffineProjection
open SignalY.Recovery SignalY.RecursiveAffine
 def Image (n k : Nat) (s : Word (k+n) -> Prop) (x : Word n) : Prop := Exists (fun w => And (s w) (truncate n k w = x))
 theorem lift_closed (n k : Nat) (s : Word n -> Prop) (hs : Closed s) : Closed (fun w : Word (k+n) => s (truncate n k w)) := by
  intro a b ha hb
  rw [affine_parent]
  exact hs _ _ ha hb
 theorem image_closed (n k : Nat) (s : Word (k+n) -> Prop) (hs : Closed s) : Closed (Image n k s) := by
  intro a b ha hb
  obtain ⟨x,hx,ex⟩ := ha
  obtain ⟨y,hy,ey⟩ := hb
  exact ⟨wordThird x y, hs x y hx hy, by rw [affine_parent,ex,ey]⟩
 theorem hull_projection (n k : Nat) (s : Word (k+n) -> Prop) (p : Word n) : Image n k (Hull s) p <-> Hull (Image n k s) p := by
  constructor
  . rintro ⟨x,hx,he⟩ t ht hs
    have h := hx (fun y => t (truncate n k y)) (lift_closed n k t ht) (fun y hy => hs _ ⟨y,hy,rfl⟩)
    exact he ▸ h
  . intro h
    apply h (Image n k (Hull s)) (image_closed n k _ (closed s))
    rintro y ⟨x,hx,he⟩
    exact ⟨x,extensive s x hx,he⟩
end SignalY.AffineProjection