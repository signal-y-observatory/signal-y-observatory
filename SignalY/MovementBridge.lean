import SignalY.GeneralMovement
import SignalY.CylinderConnection
namespace SignalY.MovementBridge
open SignalY.Recovery SignalY.AffineProjection
 def Parent (n k : Nat) : Tracework.Rel (Word (k+n)) (Word n) := fun w p => truncate n k w = p
 theorem forward_parent (n k : Nat) (s : Word (k+n) -> Prop) (p : Word n) : Tracework.forward (Parent n k) s p <-> Image n k s p := Iff.rfl
 theorem residual_parent (n k : Nat) (s : Word n -> Prop) (w : Word (k+n)) : Tracework.residual (Parent n k) s w <-> s (truncate n k w) := by
  constructor
  . intro h; exact h _ rfl
  . intro h p hp; exact hp ▸ h
 theorem reverse_parent (n k : Nat) (s : Word n -> Prop) (w : Word (k+n)) : Tracework.forward (Tracework.rev (Parent n k)) s w <-> s (truncate n k w) := by
  constructor
  . rintro ⟨p,hp,he⟩; exact he.symm ▸ hp
  . intro h; exact ⟨_,h,rfl⟩
end SignalY.MovementBridge