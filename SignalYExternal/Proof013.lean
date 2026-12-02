import SignalY
namespace ExternalAudit013
 def count (xs : List Bool) : Nat := (xs.filter id).length
 def combine (xs ys : List Bool) : List Bool := xs.flatMap (fun x => ys.map (fun y => x != y))
 theorem count_append (xs ys : List Bool) : count (xs ++ ys) = count xs + count ys := by simp [count, List.filter_append]
 theorem count_map (x : Bool) (ys : List Bool) : count (ys.map (fun y => x != y)) = if x then ys.length - count ys else count ys := by
  induction ys with
  | nil => cases x <;> rfl
  | cons y ys ih =>
    have h : (ys.filter id).length <= ys.length := List.length_filter_le _ _
    cases x <;> cases y <;> simp_all [count] <;> omega
 theorem bridge (xs ys : List Bool) : count (combine xs ys) = count xs * (ys.length-count ys) + (xs.length-count xs)*count ys := by
  induction xs with
  | nil => simp [combine,count]
  | cons x xs ih =>
    have h : count xs <= xs.length := List.length_filter_le _ _
    rw [show combine (x::xs) ys = (ys.map (fun y => x != y)) ++ combine xs ys from rfl, count_append]
    rw [count_map,ih]
    have e : xs.length + 1 - count xs = (xs.length-count xs)+1 := by omega
    have e2 : xs.length + 1 - (count xs+1) = xs.length-count xs := by omega
    cases x
    case false =>
      simp only [Bool.false_eq_true, if_false, List.length_cons]
      have ec : count (false::xs) = count xs := rfl
      rw [ec,e,Nat.add_mul]
      omega
    case true =>
      simp only [if_true,List.length_cons]
      have ec : count (true::xs) = count xs+1 := rfl
      rw [ec,e2,Nat.add_mul]
      omega
#print axioms bridge
end ExternalAudit013



