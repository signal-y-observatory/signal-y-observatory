import SetspaceDivisorEquiv
import SetspaceComposite
namespace SignalY.SetspaceDivisorCharacter
open scoped BigOperators
open SignalY.SetspaceDivisorEquiv
noncomputable def weight (n d : ℕ) (z : ℂ) : ℂ :=
  Complex.exp (z * ((Real.log (d : ℝ) : ℂ) - (Real.log (n : ℝ) : ℂ)/2))
theorem weight_mul (m n a b : ℕ) (hm : m ≠ 0) (hn : n ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (z : ℂ) :
    weight (m*n) (a*b) z = weight m a z * weight n b z := by
  unfold weight
  rw [← Complex.exp_add]
  push_cast
  rw [Real.log_mul (by exact_mod_cast ha) (by exact_mod_cast hb),
      Real.log_mul (by exact_mod_cast hm) (by exact_mod_cast hn)]
  push_cast
  congr 1
  ring
noncomputable def character (n : ℕ) (z : ℂ) : ℂ :=
  ∑ d ∈ n.divisors, weight n d z
theorem divisor_nonzero (n d : ℕ) (h : d ∈ n.divisors) : d ≠ 0 := by
  obtain ⟨hd, hn⟩ := Nat.mem_divisors.mp h
  intro he
  subst d
  exact hn (Nat.zero_dvd.mp hd)
theorem encode_weight (m n : ℕ) (hm : m ≠ 0) (hn : n ≠ 0)
    (x : D m × D n) (z : ℂ) :
    weight (m*n) (encode m n x).val z =
      weight m x.1.val z * weight n x.2.val z := by
  exact weight_mul m n _ _ hm hn
    (divisor_nonzero _ _ x.1.property) (divisor_nonzero _ _ x.2.property) z
#print axioms weight_mul
#print axioms divisor_nonzero
#print axioms encode_weight
end SignalY.SetspaceDivisorCharacter
