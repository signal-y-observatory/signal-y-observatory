import SetspaceDivisorCharacter
namespace SignalY.SetspaceDivisorProduct
open scoped BigOperators
open SignalY.SetspaceDivisorEquiv SignalY.SetspaceDivisorCharacter
theorem character_mul (m n : ℕ) (hc : m.Coprime n) (hm : m ≠ 0) (hn : n ≠ 0)
    (z : ℂ) : character (m*n) z = character m z * character n z := by
  classical
  unfold character
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product']
  symm
  apply Finset.sum_nbij (fun x : ℕ × ℕ => x.1*x.2)
  · intro x hx
    have hh := Finset.mem_product.mp hx
    exact SetspaceDivisorCarrier.combine m n _ _ hh.1 hh.2
  · intro x hx y hy he
    have h1 := Finset.mem_product.mp hx
    have h2 := Finset.mem_product.mp hy
    have h := SetspaceDivisorBijection.unique_pair m n x.1 x.2 y.1 y.2 hc
      (Nat.mem_divisors.mp h1.1).1 (Nat.mem_divisors.mp h1.2).1
      (Nat.mem_divisors.mp h2.1).1 (Nat.mem_divisors.mp h2.2).1 he
    exact Prod.ext h.1 h.2
  · intro d hd
    obtain ⟨a,ha,b,hb,he⟩ := SetspaceDivisorCarrier.split m n d hc hm hn hd
    exact ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,he⟩
  · intro x hx
    have hh := Finset.mem_product.mp hx
    exact (weight_mul m n _ _ hm hn (divisor_nonzero _ _ hh.1)
      (divisor_nonzero _ _ hh.2) z).symm
#print axioms character_mul
end SignalY.SetspaceDivisorProduct
