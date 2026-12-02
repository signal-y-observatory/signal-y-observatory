import SignalY.MovementBridge
namespace SignalY.MovementAdjunction
open SignalY.Recovery SignalY.AffineProjection SignalY.MovementBridge
 theorem parent_adjunction (n k : Nat) (s : Word (k+n) -> Prop) (t : Word n -> Prop) : (forall p, Image n k s p -> t p) <-> (forall w, s w -> t (truncate n k w)) := by
  constructor
  . intro h w hw; exact h _ ⟨w,hw,rfl⟩
  . intro h p hp; obtain ⟨w,hw,he⟩ := hp; exact he ▸ h w hw
 theorem forward_union (n k : Nat) (s t : Word (k+n) -> Prop) (p : Word n) : Image n k (fun w => Or (s w) (t w)) p <-> Or (Image n k s p) (Image n k t p) := by
  constructor
  . rintro ⟨w,h,he⟩; cases h with
    | inl hs => exact Or.inl ⟨w,hs,he⟩
    | inr ht => exact Or.inr ⟨w,ht,he⟩
  . intro h; cases h with
    | inl hs => obtain ⟨w,hw,he⟩ := hs; exact ⟨w,Or.inl hw,he⟩
    | inr ht => obtain ⟨w,hw,he⟩ := ht; exact ⟨w,Or.inr hw,he⟩
 theorem residual_meet (n k : Nat) (s t : Word n -> Prop) (w : Word (k+n)) : Tracework.residual (Parent n k) (fun p => And (s p) (t p)) w <-> And (Tracework.residual (Parent n k) s w) (Tracework.residual (Parent n k) t w) := by
  simp only [residual_parent]
end SignalY.MovementAdjunction