import SignalY
namespace ExternalAudit016
open SignalY.Recovery SignalY.CarrierRelation
 def carrier (n : Nat) (a : Fin (3^n)) : Word n := decode n a.val
 theorem recover (n : Nat) (a : Fin (3^n)) : encode n (carrier n a) = a.val := reconstruct n a.val a.isLt
 theorem faithful (n : Nat) (a b : Fin (3^n)) : carrier n a = carrier n b -> a = b := by
  intro h
  apply Fin.ext
  have e := congrArg (encode n) h
  rw [recover,recover] at e
  exact e
 theorem transport {A C : Type} {n m k : Nat} (f : A -> Word n) (g : C -> Word k) (r : Tracework.Rel A (Fin (3^m))) (s : Tracework.Rel (Fin (3^m)) C) (x : Word n) (z : Word k) : Transport f g (Tracework.comp r s) x z <-> Tracework.comp (Transport f (carrier m) r) (Transport (carrier m) g s) x z := composition_transport f (carrier m) g (faithful m) r s x z
#print axioms recover
#print axioms faithful
#print axioms transport
end ExternalAudit016
