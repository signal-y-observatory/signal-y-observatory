import SignalY
open SignalY.Recovery SignalY.RecursiveAffine SignalY.AffineProjection
 theorem repeated_horizon (n k j : Nat) (s : Word (j+(k+n)) -> Prop) (p : Word n) :
    Image n k (Image (k+n) j (Hull s)) p <-> Hull (Image n k (Image (k+n) j s)) p := by
  have h : Image (k+n) j (Hull s) = Hull (Image (k+n) j s) := by
    funext x
    exact propext (hull_projection (k+n) j s x)
  rw [h]
  exact hull_projection n k (Image (k+n) j s) p
#print axioms repeated_horizon
