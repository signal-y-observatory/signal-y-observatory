import SignalY.CarrierLattice
namespace SignalY.CarrierRelation
open SignalY.Recovery
 def Transport {A B : Type} {n m : Nat} (f : A -> Word n) (g : B -> Word m) (r : Tracework.Rel A B) : Tracework.Rel (Word n) (Word m) := fun x y => Exists (fun a => Exists (fun b => And (r a b) (And (f a = x) (g b = y))))
 theorem reverse_transport {A B : Type} {n m : Nat} (f : A -> Word n) (g : B -> Word m) (r : Tracework.Rel A B) (x : Word n) (y : Word m) : Transport g f (Tracework.rev r) y x <-> Transport f g r x y := by
  constructor
  . rintro ⟨b,a,h,hb,ha⟩; exact ⟨a,b,h,ha,hb⟩
  . rintro ⟨a,b,h,ha,hb⟩; exact ⟨b,a,h,hb,ha⟩
 theorem composition_transport {A B C : Type} {n m k : Nat} (f : A -> Word n) (g : B -> Word m) (h : C -> Word k) (inj : forall a b, g a = g b -> a = b) (r : Tracework.Rel A B) (s : Tracework.Rel B C) (x : Word n) (z : Word k) : Transport f h (Tracework.comp r s) x z <-> Tracework.comp (Transport f g r) (Transport g h s) x z := by
  constructor
  . rintro ⟨a,c,⟨b,hr,hs⟩,ha,hc⟩
    exact ⟨g b,⟨a,b,hr,ha,rfl⟩,⟨b,c,hs,rfl,hc⟩⟩
  . rintro ⟨y,⟨a,b,hr,ha,hb⟩,⟨b2,c,hs,hb2,hc⟩⟩
    have e := inj b b2 (hb.trans hb2.symm)
    exact ⟨a,c,⟨b,hr,e.symm ▸ hs⟩,ha,hc⟩
end SignalY.CarrierRelation