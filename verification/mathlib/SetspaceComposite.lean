import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic
namespace SignalY.SetspaceComposite
open scoped BigOperators
noncomputable def weight (p : ℝ) (A a : ℕ) (z : ℂ) : ℂ :=
  Complex.exp (((a : ℂ) - (A : ℂ)/2)*z*(Real.log p : ℂ))
theorem weight_split (p q : ℝ) (A B a b : ℕ) (z : ℂ) :
    Complex.exp (((a : ℂ)-(A : ℂ)/2)*z*(Real.log p : ℂ) +
      ((b : ℂ)-(B : ℂ)/2)*z*(Real.log q : ℂ)) =
    weight p A a z * weight q B b z := by
  exact Complex.exp_add _ _
theorem grid_factor (p q : ℝ) (A B : ℕ) (z : ℂ) :
    (∑ a ∈ Finset.range (A+1), ∑ b ∈ Finset.range (B+1),
      Complex.exp (((a : ℂ)-(A : ℂ)/2)*z*(Real.log p : ℂ) +
        ((b : ℂ)-(B : ℂ)/2)*z*(Real.log q : ℂ))) =
    (∑ a ∈ Finset.range (A+1), weight p A a z) *
    (∑ b ∈ Finset.range (B+1), weight q B b z) := by
  simp only [weight_split, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm
theorem geometric_sum (q : ℂ) (n : ℕ) :
    (q-1)*(∑ a ∈ Finset.range n, q^a) = q^n-1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring
theorem weight_factor (p : ℝ) (A a : ℕ) (z : ℂ) :
    weight p A a z = Complex.exp (-((A : ℂ)*z*(Real.log p : ℂ))/2) *
      (Complex.exp (z*(Real.log p : ℂ)))^a := by
  rw [weight, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  ring
#print axioms weight_split
#print axioms grid_factor
#print axioms geometric_sum
#print axioms weight_factor
end SignalY.SetspaceComposite
