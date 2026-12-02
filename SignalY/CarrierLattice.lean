import SignalY.CarrierRefinement
namespace SignalY.CarrierLattice
open SignalY.Recovery SignalY.CarrierRefinement
 theorem join_transport {A : Type} {n : Nat} (f : A -> Word n) (s t : A -> Prop) (w : Word n) : Transport f (fun a => Or (s a) (t a)) w <-> Or (Transport f s w) (Transport f t w) := by
  constructor
  . rintro ⟨a,h,he⟩; cases h with
    | inl hs => exact Or.inl ⟨a,hs,he⟩
    | inr ht => exact Or.inr ⟨a,ht,he⟩
  . intro h; cases h with
    | inl hs => obtain ⟨a,ha,he⟩ := hs; exact ⟨a,Or.inl ha,he⟩
    | inr ht => obtain ⟨a,ha,he⟩ := ht; exact ⟨a,Or.inr ha,he⟩
 theorem meet_transport {A : Type} {n : Nat} (f : A -> Word n) (inj : forall a b, f a = f b -> a = b) (s t : A -> Prop) (w : Word n) : Transport f (fun a => And (s a) (t a)) w <-> And (Transport f s w) (Transport f t w) := by
  constructor
  . rintro ⟨a,h,he⟩; exact ⟨⟨a,h.1,he⟩,⟨a,h.2,he⟩⟩
  . rintro ⟨⟨a,ha,haw⟩,⟨b,hb,hbw⟩⟩
    have h := inj a b (haw.trans hbw.symm)
    exact ⟨a,⟨ha,h.symm ▸ hb⟩,haw⟩
end SignalY.CarrierLattice