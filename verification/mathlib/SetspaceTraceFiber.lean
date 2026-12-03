import SetspaceMasterTrace
namespace SignalY.SetspaceTraceFiber
open scoped BigOperators
open SignalY.SetspaceMasterTrace SignalY.SetspaceDivisorCharacter
theorem fiber_membership (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) (n : ℕ) :
    (a,b) ∈ n.divisorsAntidiagonal ↔ a*b=n := by
  rw [Nat.mem_divisorsAntidiagonal]
  constructor
  · exact And.left
  · intro h
    exact ⟨h, h ▸ mul_ne_zero ha hb⟩
theorem fiber_sum (n : ℕ) (w z : ℂ) :
    (∑ x ∈ n.divisorsAntidiagonal, power x.1 (-(w-z)) * power x.2 (-(w+z))) =
      character n (2*z) * power n (-w) := by
  unfold character
  rw [Finset.sum_mul]
  rw [Nat.sum_divisorsAntidiagonal (fun a b : ℕ => power a (-(w-z)) * power b (-(w+z))) ]
  apply Finset.sum_congr rfl
  intro a ha
  have hd := Nat.mem_divisors.mp ha
  have he : a*(n/a) = n := Nat.mul_div_cancel' hd.1
  have ha0 : a ≠ 0 := divisor_nonzero n a ha
  have hb0 : n/a ≠ 0 := by
    intro h
    rw [h,mul_zero] at he
    exact hd.2 he.symm
  have h := coefficient a (n/a) ha0 hb0 w z
  rw [he] at h
  exact h.symm
#print axioms fiber_membership
#print axioms fiber_sum
end SignalY.SetspaceTraceFiber
