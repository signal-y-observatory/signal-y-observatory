import SignalY.RelationalContinuity
namespace SignalY.RecursiveAffine
open SignalY.Recovery
 def Closed {n : Nat} (s : Word n -> Prop) : Prop := forall a b, s a -> s b -> s (wordThird a b)
 def Hull {n : Nat} (s : Word n -> Prop) (x : Word n) : Prop := forall t : Word n -> Prop, Closed t -> (forall y, s y -> t y) -> t x
 theorem extensive {n : Nat} (s : Word n -> Prop) (x : Word n) (h : s x) : Hull s x := fun _ _ ht => ht x h
 theorem closed {n : Nat} (s : Word n -> Prop) : Closed (Hull s) := by
  intro a b ha hb t ht hs
  exact ht a b (ha t ht hs) (hb t ht hs)
 theorem least {n : Nat} (s t : Word n -> Prop) (ht : Closed t) (h : forall x, s x -> t x) : forall x, Hull s x -> t x := fun _ hx => hx t ht h
 theorem idempotent {n : Nat} (s : Word n -> Prop) (x : Word n) : Hull (Hull s) x <-> Hull s x := by
  constructor
  . intro h; exact h (Hull s) (closed s) (fun _ hy => hy)
  . exact extensive (Hull s) x
end SignalY.RecursiveAffine