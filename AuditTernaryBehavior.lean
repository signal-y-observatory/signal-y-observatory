import SignalY.Coordinates
namespace SignalY.Audit.TernaryBehavior
open SignalY.Recovery

def add : (n : Nat) → Word n → Word n → Word n
  | 0, _, _ => ()
  | n+1, (a,x), (b,y) => (a+b,add n x y)

def delta : (n : Nat) → Word n → Word n → Word n
  | 0, _, _ => ()
  | n+1, (a,x), (b,y) => (b-a,delta n x y)

theorem recover_delta (n : Nat) (a r : Word n) :
    delta n a (add n a r) = r := by
  induction n with
  | zero => cases r; rfl
  | succ n ih =>
    rcases a with ⟨a,x⟩
    rcases r with ⟨r,y⟩
    change (a+r-a,delta n x (add n x y)) = (r,y)
    have e : ∀ a r : Fin 3, a+r-a=r := by decide
    rw [e,ih]

theorem recover_endpoint (n : Nat) (a b : Word n) :
    add n a (delta n a b) = b := by
  induction n with
  | zero => cases b; rfl
  | succ n ih =>
    rcases a with ⟨a,x⟩
    rcases b with ⟨b,y⟩
    change (a+(b-a),add n x (delta n x y)) = (b,y)
    have e : ∀ a b : Fin 3, a+(b-a)=b := by decide
    rw [e,ih]

def Locked (n : Nat) (r : Word n) := {p : Word n × Word n // p.2 = add n p.1 r}
def lift {n : Nat} {r : Word n} (f : Word n → Word n) (p : Locked n r) : Locked n r :=
  ⟨(f p.val.1,add n (f p.val.1) r),rfl⟩

theorem coordinate_gate {n : Nat} (M f : Word n → Word n)
    (hf : ∀ a b, delta n (f a) (f b) = M (delta n a b))
    (r : Word n) (p : Locked n r) :
    (f p.val.1,f p.val.2) = (lift f p).val ↔ M r = r := by
  have hr : delta n p.val.1 p.val.2 = r := by rw [p.property,recover_delta]
  have e := hf p.val.1 p.val.2
  rw [hr] at e
  constructor
  · intro h
    have hs : f p.val.2 = add n (f p.val.1) r := congrArg Prod.snd h
    rw [hs,recover_delta] at e
    exact e.symm
  · intro h
    rw [h] at e
    exact Prod.ext rfl ((recover_endpoint n (f p.val.1) (f p.val.2)).symm.trans
      (congrArg (add n (f p.val.1)) e))

#print axioms recover_delta
#print axioms recover_endpoint
#print axioms coordinate_gate
end SignalY.Audit.TernaryBehavior