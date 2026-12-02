import SignalY.MovementBridge
open SignalY.Recovery SignalY.RecursiveAffine SignalY.MovementBridge SignalY.AffineProjection
namespace SignalY.AffineBackwardAlignment
 theorem backward_alignment (n k : Nat) (s : Word (k+n) -> Prop) (q : Word n -> Prop) (hq : Closed q) :
    (forall p, Tracework.forward (Parent n k) (Hull s) p -> q p) <->
    (forall w, s w -> Tracework.residual (Parent n k) q w) := by
  constructor
  . intro h w hw
    exact (residual_parent n k q w).mpr (h (truncate n k w) ((forward_parent n k (Hull s) _).mpr (Exists.intro w (And.intro (extensive s w hw) rfl))))
  . intro h p hp
    have hi := (forward_parent n k (Hull s) p).mp hp
    apply least (Image n k s) q hq _ p ((hull_projection n k s p).mp hi)
    intro x hx
    obtain ⟨w,hw,he⟩ := hx
    rw [← he]
    exact (residual_parent n k q w).mp (h w hw)
end SignalY.AffineBackwardAlignment