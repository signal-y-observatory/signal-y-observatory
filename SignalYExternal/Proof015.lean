import SignalY
namespace ExternalAudit015
 def responses : List (List Bool) -> List Bool
 | [] => [false]
 | xs::rest => (false::xs).flatMap (fun x => (responses rest).map (fun y => x != y))
 def choices : List (List Bool) -> List (List Nat)
 | [] => [[]]
 | xs::rest => (List.range (xs.length+1)).flatMap (fun i => (choices rest).map (fun q => i::q))
 theorem flat_length {A B : Type} (xs : List A) (f : A -> List B) (n : Nat) (h : forall x, (f x).length = n) : (xs.flatMap f).length = xs.length*n := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons,h,ih,Nat.succ_mul,Nat.add_comm]
 theorem multiplicity (xs : List (List Bool)) : (choices xs).length = (responses xs).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [choices,responses]
    rw [flat_length _ _ (choices xs).length (by intro i; simp),flat_length _ _ (responses xs).length (by intro i; simp)]
    simp [ih]
#print axioms multiplicity
end ExternalAudit015
