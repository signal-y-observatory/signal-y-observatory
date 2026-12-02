import SignalY
namespace ExternalAudit011
 def compose (a b : Int × Int) : Int × Int := (a.1*b.1+a.2*b.2,a.1*b.2+a.2*b.1)
 def aggregate : List (Int × Int) -> Int × Int
 | [] => (1,0)
 | x::xs => compose x (aggregate xs)
 theorem invariants (xs : List (Int × Int)) (t b : Nat) (ht : forall x, x ∈ xs -> x.1+x.2 = (t : Int)) (hb : forall x, x ∈ xs -> (x.1-x.2).natAbs <= b) : (aggregate xs).1+(aggregate xs).2 = (t : Int)^xs.length ∧ ((aggregate xs).1-(aggregate xs).2).natAbs <= b^xs.length := by
  induction xs with
  | nil => simp [aggregate]
  | cons x xs ih =>
    have hx := ht x (by simp)
    have hy := hb x (by simp)
    obtain ⟨it,ib⟩ := ih (fun y hy => ht y (by simp [hy])) (fun y hy => hb y (by simp [hy]))
    constructor
    · have e : (compose x (aggregate xs)).1+(compose x (aggregate xs)).2 = (x.1+x.2)*((aggregate xs).1+(aggregate xs).2) := by simp [compose, Int.add_mul, Int.mul_add]; omega
      simp only [aggregate, List.length_cons]; rw [e,hx,it,Int.pow_succ,Int.mul_comm]
    · have e : (compose x (aggregate xs)).1-(compose x (aggregate xs)).2 = (x.1-x.2)*((aggregate xs).1-(aggregate xs).2) := by simp [compose, Int.sub_mul, Int.mul_sub]; omega
      simp only [aggregate,List.length_cons]; rw [e,Int.natAbs_mul,Nat.pow_succ,Nat.mul_comm (b^xs.length) b]; exact Nat.mul_le_mul hy ib
 theorem lower (xs : List (Int × Int)) (t b : Nat) (ht : forall x, x ∈ xs -> x.1+x.2 = (t : Int)) (hb : forall x, x ∈ xs -> (x.1-x.2).natAbs <= b) : (t : Int)^xs.length - (b^xs.length : Nat) <= 2*(aggregate xs).2 := by
  obtain ⟨e,h⟩ := invariants xs t b ht hb
  have q : (aggregate xs).1-(aggregate xs).2 <= ((aggregate xs).1-(aggregate xs).2).natAbs := Int.le_natAbs
  omega
#print axioms invariants
#print axioms lower
end ExternalAudit011