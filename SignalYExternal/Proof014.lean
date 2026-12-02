import SignalY
namespace ExternalAudit014
 def count (xs : List Bool) : Nat := (xs.filter id).length
 def combine (xs ys : List Bool) : List Bool := xs.flatMap (fun x => ys.map (fun y => x != y))
 def enumerate : List (List Bool) -> List Bool
 | [] => [false]
 | xs::rest => combine (false::xs) (enumerate rest)
 theorem identity_head (xs : List (List Bool)) : exists tail, enumerate xs = false::tail := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    obtain ⟨tail,h⟩ := ih
    simp [enumerate,combine,h]
 theorem exclusion (xs : List (List Bool)) : count (enumerate xs).tail = count (enumerate xs) ∧ (enumerate xs).tail.length + 1 = (enumerate xs).length := by
  obtain ⟨tail,h⟩ := identity_head xs
  rw [h]
  simp [count]
#print axioms exclusion
end ExternalAudit014