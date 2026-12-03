import SetspacePrimeBridge
import SetspaceDivisorProduct
import Mathlib.Data.Nat.Factorization.Induction
namespace SignalY.SetspaceAllDivisors
open SignalY.SetspaceDivisorCharacter
theorem all_zero (n : ℕ) (hn : n ≠ 0) (z : ℂ)
    (h : character n z = 0) : z.re = 0 := by
  revert hn h
  refine Nat.recOnPrimeCoprime (motive := fun n => n ≠ 0 → character n z = 0 → z.re = 0) ?_ ?_ ?_ n
  · intro hn
    exact (hn rfl).elim
  · intro p A hp hn h
    exact SetspacePrimeBridge.prime_zero p A hp z h
  · intro a b ha hb hc iha ihb hn h
    have ha0 : a ≠ 0 := by omega
    have hb0 : b ≠ 0 := by omega
    rw [SetspaceDivisorProduct.character_mul a b hc ha0 hb0 z] at h
    rcases mul_eq_zero.mp h with h | h
    · exact iha ha0 h
    · exact ihb hb0 h
#print axioms all_zero
end SignalY.SetspaceAllDivisors
