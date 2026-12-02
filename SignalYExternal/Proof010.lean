import SignalY
namespace ExternalAudit010
 def balanceProduct : List Int -> Int
 | [] => 1
 | x::xs => x * balanceProduct xs
 theorem bound (xs : List Int) (b : Nat) (h : forall x, x ∈ xs -> x.natAbs <= b) : (balanceProduct xs).natAbs <= b^xs.length := by
  induction xs with
  | nil => simp [balanceProduct]
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp only [balanceProduct, Int.natAbs_mul, List.length_cons, Nat.pow_succ]
    rw [Nat.mul_comm (b^xs.length) b]
    exact Nat.mul_le_mul hx ht
#print axioms bound
end ExternalAudit010