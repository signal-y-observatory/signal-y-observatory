import SignalY.RelationBoundary
namespace SignalY.RelationRecovery
open SignalY.Recovery SignalY.CarrierRelation
 theorem recover_relation {A B : Type} {n m : Nat} (f : A -> Word n) (g : B -> Word m) (hf : forall a b, f a = f b -> a = b) (hg : forall a b, g a = g b -> a = b) (r : Tracework.Rel A B) (a : A) (b : B) : Transport f g r (f a) (g b) <-> r a b := by
  constructor
  . rintro ⟨a2,b2,hr,ha,hb⟩
    have ea := hf a2 a ha
    have eb := hg b2 b hb
    subst a2
    subst b2
    exact hr
  . intro hr; exact ⟨a,b,hr,rfl,rfl⟩
 theorem relation_identity {A B : Type} {n m : Nat} (f : A -> Word n) (g : B -> Word m) (hf : forall a b, f a = f b -> a = b) (hg : forall a b, g a = g b -> a = b) (r s : Tracework.Rel A B) (h : forall x y, Transport f g r x y <-> Transport f g s x y) (a : A) (b : B) : r a b <-> s a b := by
  exact (recover_relation f g hf hg r a b).symm.trans ((h (f a) (g b)).trans (recover_relation f g hf hg s a b))
end SignalY.RelationRecovery