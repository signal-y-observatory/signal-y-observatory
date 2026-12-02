import SignalY.AtomicCylinder
namespace SignalY.CarrierRefinement
open SignalY.Recovery SignalY.AffineProjection
 def Transport {A : Type} {n : Nat} (f : A -> Word n) (s : A -> Prop) (w : Word n) : Prop := Exists (fun a => And (s a) (f a = w))
 theorem refinement {A : Type} (n k : Nat) (f : A -> Word (k+n)) (s : A -> Prop) (p : Word n) : Image n k (Transport f s) p <-> Exists (fun a => And (s a) (encode (k+n) (f a) % 3^n = encode n p)) := by
  constructor
  . rintro ⟨w,⟨a,ha,hw⟩,hp⟩
    subst w
    exact ⟨a,ha,(connected_parent n k (f a)).symm.trans (congrArg (encode n) hp)⟩
  . rintro ⟨a,ha,hr⟩
    refine ⟨f a,⟨a,ha,rfl⟩,?_⟩
    simpa only [recover] using congrArg (decode n) ((connected_parent n k (f a)).trans hr)
 theorem membership {A : Type} {n : Nat} (f : A -> Word n) (inj : forall a b, f a = f b -> a = b) (s : A -> Prop) (a : A) : Transport f s (f a) <-> s a := by
  constructor
  . rintro ⟨b,hb,he⟩; exact inj b a he ▸ hb
  . intro h; exact ⟨a,h,rfl⟩
end SignalY.CarrierRefinement