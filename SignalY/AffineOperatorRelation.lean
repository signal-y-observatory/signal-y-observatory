import SignalY.AffineOperator
namespace SignalY.AffineOperator
open SignalY.AffineHermitianFixed

def liftRelation {n m : Nat} {r : Fixed n} {s : Fixed m}
    (R : Tracework.Rel (Fixed n) (Fixed m)) : Tracework.Rel (Locked r) (Locked s) :=
  fun a b => R (decode a) (decode b)

theorem relation_composition {n m k : Nat} {r : Fixed n} {s : Fixed m} {t : Fixed k}
    (R : Tracework.Rel (Fixed n) (Fixed m)) (S : Tracework.Rel (Fixed m) (Fixed k))
    (a : Locked r) (c : Locked t) :
    Tracework.comp (liftRelation (s:=s) R) (liftRelation S) a c ↔
      liftRelation (Tracework.comp R S) a c := by
  constructor
  · rintro ⟨b,hR,hS⟩
    exact ⟨decode b,hR,hS⟩
  · rintro ⟨b,hR,hS⟩
    exact ⟨encode s b,hR,hS⟩

theorem relation_reverse {n m : Nat} {r : Fixed n} {s : Fixed m}
    (R : Tracework.Rel (Fixed n) (Fixed m)) (a : Locked r) (b : Locked s) :
    liftRelation (Tracework.rev R) b a ↔ liftRelation R a b := Iff.rfl

theorem graph_lift {n : Nat} {r : Fixed n} (f : Fixed n → Fixed n) (a b : Locked r) :
    liftRelation (fun x y => f x=y) a b ↔ lift f a=b := by
  constructor
  · intro h
    change f (decode a)=decode b at h
    change encode r (f (decode a))=b
    rw [h,encode_decode]
  · intro h
    exact congrArg decode h

theorem intermediate_recovery {n : Nat} {r : Fixed n} (f g : Fixed n → Fixed n)
    (a c : Locked r) (h : lift g (lift f a)=c) :
    ∃ b : Locked r, lift f a=b ∧ lift g b=c ∧
      ∀ d : Locked r, lift f a=d → lift g d=c → d=b := by
  exact ⟨lift f a,rfl,h,fun d hd _ => hd.symm⟩
#print axioms relation_composition
#print axioms relation_reverse
#print axioms graph_lift
#print axioms intermediate_recovery
end SignalY.AffineOperator

namespace SignalY.AffineOperator
open SignalY.AffineHermitianFixed

theorem relation_witness_recovery {n m k : Nat} {r : Fixed n} {s : Fixed m} {t : Fixed k}
    (R : Tracework.Rel (Fixed n) (Fixed m)) (S : Tracework.Rel (Fixed m) (Fixed k))
    (a : Locked r) (c : Locked t)
    (b : {b : Fixed m // R (decode a) b ∧ S b (decode c)}) :
    ∃ w : Locked s, liftRelation R a w ∧ liftRelation S w c ∧
      decode w=b.val ∧ (∀ v : Locked s, decode v=b.val → v=w) := by
  refine ⟨encode s b.val,b.property.1,b.property.2,rfl,?_⟩
  intro v h
  rw [← encode_decode v,h]

theorem lift_reflects_commutation {n : Nat} (r : Fixed n) (f g : Fixed n → Fixed n) :
    (∀ p : Locked r, lift f (lift g p)=lift g (lift f p)) ↔
    (∀ a : Fixed n, f (g a)=g (f a)) := by
  constructor
  · intro h a
    exact congrArg decode (h (encode r a))
  · intro h p
    rw [lift_composition,lift_composition]
    change encode r (f (g (decode p)))=encode r (g (f (decode p)))
    rw [h]
#print axioms relation_witness_recovery
#print axioms lift_reflects_commutation
end SignalY.AffineOperator

namespace SignalY.AffineOperator
open SignalY.AffineHermitianFixed

theorem ordered_operator_replay {n : Nat} {r : Fixed n}
    (fs : List (Fixed n → Fixed n)) (p : Locked r) :
    fs.foldl (fun q f => lift f q) p =
      encode r (fs.foldl (fun a f => f a) (decode p)) := by
  induction fs generalizing p with
  | nil => exact (encode_decode p).symm
  | cons f fs ih =>
    exact ih (lift f p)

theorem ordered_operator_locked {n : Nat} {r : Fixed n}
    (fs : List (Fixed n → Fixed n)) (p : Locked r) :
    (fs.foldl (fun q f => lift f q) p).val.2 =
      addFixed (fs.foldl (fun q f => lift f q) p).val.1 r :=
  (fs.foldl (fun q f => lift f q) p).property

theorem ordered_operator_backward {n : Nat} {r : Fixed n}
    (fs : List (Fixed n → Fixed n)) (hf : ∀ f ∈ fs, Function.Injective f)
    (a b : Locked r)
    (h : fs.foldl (fun q f => lift f q) a = fs.foldl (fun q f => lift f q) b) : a=b := by
  induction fs generalizing a b with
  | nil => exact h
  | cons f fs ih =>
    have e := ih (fun g hg => hf g (by simp [hg])) (lift f a) (lift f b) h
    have d : decode a=decode b := hf f (by simp) (congrArg decode e)
    rw [← encode_decode a, ← encode_decode b,d]
#print axioms ordered_operator_replay
#print axioms ordered_operator_locked
#print axioms ordered_operator_backward
end SignalY.AffineOperator
