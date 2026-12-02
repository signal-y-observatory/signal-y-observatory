import SignalY.RelationRecovery
namespace SignalY.RelationReplay
open SignalY.Recovery SignalY.CarrierRelation SignalY.RelationRecovery SignalY.RelationalContinuity
 theorem replay_relation {A B : Type} {n m : Nat} (f : A -> Word n) (g : B -> Word m) (hf : forall a b, f a = f b -> a = b) (hg : forall a b, g a = g b -> a = b) (r : Tracework.Rel A B) (a : A) (b : B) : Transport f g r (restore n (f a)) (restore m (g b)) <-> r a b := by
  rw [restore_identity,restore_identity]
  exact recover_relation f g hf hg r a b
 theorem replay_endpoint {A : Type} {n : Nat} (f : A -> Word n) (hf : forall a b, f a = f b -> a = b) (a b : A) : restore n (f a) = restore n (f b) <-> a = b := by
  rw [restore_identity,restore_identity]
  exact ⟨hf a b,fun h => congrArg f h⟩
end SignalY.RelationReplay