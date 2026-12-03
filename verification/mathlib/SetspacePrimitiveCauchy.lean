import SetspacePrimitiveEnergy
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
namespace SignalY.SetspacePrimitiveCauchy
open SignalY.SetspacePrimitiveCard SignalY.SetspacePrimitiveVector
open SignalY.SetspacePrimitiveSum SignalY.SetspacePrimitiveEnergy
open SignalY.SetspacePrimeField SignalY.SetspaceFieldFiberBinding
theorem primitive_cauchy (n : ℕ) (u v : ℝ) :
    (∑ i : Primitive n, primitive n u v i)^2 ≤
      (Fintype.card (Primitive n) : ℝ) * energySq n u v := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Primitive n))
    (fun _ => (1 : ℝ)) (primitive n u v)
  simpa [energySq] using h
theorem field_energy_bound (n : ℕ) (u v : ℝ) :
    |∑ d ∈ depths n, actualChannel n d u v| ≤
      Real.sqrt (Fintype.card (Primitive n) : ℝ) * energy n u v := by
  rw [← primitive_sum n u v]
  have h := primitive_cauchy n u v
  have hc : 0 ≤ (Fintype.card (Primitive n) : ℝ) := by positivity
  have he : 0 ≤ energy n u v := Real.sqrt_nonneg _
  have hr : 0 ≤ Real.sqrt (Fintype.card (Primitive n) : ℝ) * energy n u v :=
    mul_nonneg (Real.sqrt_nonneg _) he
  have hh : (Real.sqrt (Fintype.card (Primitive n) : ℝ) * energy n u v)^2 =
      (Fintype.card (Primitive n) : ℝ) * energySq n u v := by
    rw [mul_pow, Real.sq_sqrt hc, energy_square]
  have ha : |∑ i : Primitive n, primitive n u v i|^2 =
      (∑ i : Primitive n, primitive n u v i)^2 := sq_abs _
  rw [← hh, ← ha] at h
  exact le_of_sq_le_sq h hr
#print axioms primitive_cauchy
#print axioms field_energy_bound
end SignalY.SetspacePrimitiveCauchy
