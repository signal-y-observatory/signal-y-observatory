import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Finset.Sort
import SignalY.SetspaceExponentUnique
namespace SignalY.SetspacePrimeBinding
open SignalY.SetspaceExponent SignalY.SetspaceExponentUnique
def coordinates (n : ℕ) : List (ℕ × ℕ) :=
  (n.primeFactors.sort).map (fun p => (p,n.factorization p))
theorem eval_product (xs : List (ℕ × ℕ)) :
    eval xs = (xs.map (fun x => x.1 ^ x.2)).prod := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x; simp [eval,ih]
theorem coordinate_prime (n : ℕ) (x : ℕ × ℕ) (hx : x ∈ coordinates n) :
    x.1.Prime := by
  unfold coordinates at hx
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
  exact Nat.prime_of_mem_primeFactors (by simpa using hp)
theorem factorization_exact (n : ℕ) (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  rw [← Nat.prod_factorization_eq_prod_primeFactors]
  exact Nat.prod_factorization_pow_eq_self hn
theorem retained_uniqueness (xs ys : List (ℕ × ℕ))
    (hb : bases xs = bases ys) (hs : separated (bases xs))
    (he : eval xs = eval ys) : xs = ys :=
  eval_unique xs ys hb hs he
#print axioms eval_product
#print axioms coordinate_prime
#print axioms factorization_exact
#print axioms retained_uniqueness
end SignalY.SetspacePrimeBinding
