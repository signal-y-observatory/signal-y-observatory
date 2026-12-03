import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic
namespace SignalY.SetspaceDivisorBijection
theorem recover_left (m n a b : ℕ) (hc : m.Coprime n)
    (ha : a ∣ m) (hb : b ∣ n) : (a*b).gcd m = a := by
  obtain ⟨k,rfl⟩ := ha
  obtain ⟨l,rfl⟩ := hb
  rw [Nat.gcd_mul_left]
  have h : b.Coprime k := hc.coprime_mul_left.coprime_mul_right_right.symm
  rw [h.gcd_eq_one,mul_one]
theorem recover_right (m n a b : ℕ) (hc : m.Coprime n)
    (ha : a ∣ m) (hb : b ∣ n) : (a*b).gcd n = b := by
  rw [mul_comm]
  exact recover_left n m b a hc.symm hb ha
theorem unique_pair (m n a b c d : ℕ) (hc : m.Coprime n)
    (ha : a ∣ m) (hb : b ∣ n) (hhc : c ∣ m) (hd : d ∣ n)
    (he : a*b=c*d) : a=c ∧ b=d := by
  constructor
  · rw [← recover_left m n a b hc ha hb, ← recover_left m n c d hc hhc hd, he]
  · rw [← recover_right m n a b hc ha hb, ← recover_right m n c d hc hhc hd, he]
#print axioms recover_left
#print axioms recover_right
#print axioms unique_pair
end SignalY.SetspaceDivisorBijection
