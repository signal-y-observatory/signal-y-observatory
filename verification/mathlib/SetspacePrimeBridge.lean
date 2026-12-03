import SetspaceDivisorCharacter
import SetspaceComplex
namespace SignalY.SetspacePrimeBridge
open scoped BigOperators
theorem geometric_eq_sum (q : ℂ) (n : ℕ) :
    SetspaceComplex.geometric q n = ∑ a ∈ Finset.range n, q^a := by
  induction n with
  | zero => simp [SetspaceComplex.geometric]
  | succ n ih =>
    have h := SetspaceComplex.telescope q (n+1)
    have h' := SetspaceComposite.geometric_sum q (n+1)
    by_cases he : q = 1
    · subst q
      simp [SetspaceComplex.geometric, ih]
    · exact mul_left_cancel₀ (sub_ne_zero.mpr he) (h.trans h'.symm)
theorem prime_weight (p A a : ℕ) (z : ℂ) :
    SetspaceDivisorCharacter.weight (p^A) (p^a) z =
      SetspaceComposite.weight p A a z := by
  unfold SetspaceDivisorCharacter.weight SetspaceComposite.weight
  push_cast
  rw [Real.log_pow, Real.log_pow]
  push_cast
  congr 1
  ring
theorem prime_bridge (p A : ℕ) (hp : p.Prime) (z : ℂ) :
    SetspaceDivisorCharacter.character (p^A) z =
      SetspaceComplex.character p A z := by
  unfold SetspaceDivisorCharacter.character SetspaceComplex.character
  rw [Nat.divisors_prime_pow hp, Finset.sum_map, geometric_eq_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  exact (prime_weight p A a z).trans (SetspaceComposite.weight_factor p A a z)
theorem prime_zero (p A : ℕ) (hp : p.Prime) (z : ℂ)
    (h : SetspaceDivisorCharacter.character (p^A) z = 0) : z.re = 0 := by
  rw [prime_bridge p A hp z] at h
  exact SetspaceComplex.character_zero p (by exact_mod_cast hp.one_lt) A z h
#print axioms geometric_eq_sum
#print axioms prime_weight
#print axioms prime_bridge
#print axioms prime_zero
end SignalY.SetspacePrimeBridge
