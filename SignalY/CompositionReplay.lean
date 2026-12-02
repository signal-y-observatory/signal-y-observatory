import SignalY.RelationReplay
namespace SignalY.CompositionReplay
open SignalY.Recovery SignalY.CarrierRelation SignalY.RelationReplay
 theorem replay_composition {A B C : Type} {n m k : Nat} (f : A -> Word n) (g : B -> Word m) (h : C -> Word k) (hf : forall a b, f a = f b -> a = b) (hg : forall a b, g a = g b -> a = b) (hh : forall a b, h a = h b -> a = b) (r : Tracework.Rel A B) (s : Tracework.Rel B C) (a : A) (c : C) : Tracework.comp (Transport f g r) (Transport g h s) (SignalY.RelationalContinuity.restore n (f a)) (SignalY.RelationalContinuity.restore k (h c)) <-> Tracework.comp r s a c := by
  rw [← composition_transport f g h hg r s]
  exact replay_relation f h hf hh (Tracework.comp r s) a c
end SignalY.CompositionReplay