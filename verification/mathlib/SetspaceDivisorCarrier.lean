import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic
namespace SignalY.SetspaceDivisorCarrier
theorem prime_coordinates (p A d : ℕ) (hp : p.Prime) :
    d ∈ (p^A).divisors ↔ ∃ a ≤ A, d = p^a :=
  Nat.mem_divisors_prime_pow hp A
theorem recover (m n d : ℕ) (hc : m.Coprime n) (hd : d ∣ m*n) :
    d.gcd m * d.gcd n = d :=
  (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hc).2 hd
theorem split (m n d : ℕ) (hc : m.Coprime n) (hm : m ≠ 0) (hn : n ≠ 0)
    (hd : d ∈ (m*n).divisors) :
    ∃ a ∈ m.divisors, ∃ b ∈ n.divisors, a*b=d := by
  refine ⟨d.gcd m, Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,hm⟩,
    d.gcd n, Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,hn⟩, ?_⟩
  exact recover m n d hc (Nat.mem_divisors.mp hd).1
theorem combine (m n a b : ℕ) (ha : a ∈ m.divisors) (hb : b ∈ n.divisors) :
    a*b ∈ (m*n).divisors := by
  obtain ⟨ha,hm⟩ := Nat.mem_divisors.mp ha
  obtain ⟨hb,hn⟩ := Nat.mem_divisors.mp hb
  exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul ha hb, mul_ne_zero hm hn⟩
#print axioms prime_coordinates
#print axioms recover
#print axioms split
#print axioms combine
end SignalY.SetspaceDivisorCarrier
