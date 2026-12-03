import SetspacePrimitiveSum
namespace SignalY.SetspacePrimitiveEnergy
open SignalY.SetspacePrimitiveCard SignalY.SetspacePrimitiveVector
open SignalY.SetspacePrimitiveSum SignalY.SetspacePrimeField SignalY.SetspaceFieldFiberBinding
noncomputable def energySq (n : ℕ) (u v : ℝ) : ℝ :=
  ∑ i : Primitive n, (primitive n u v i)^2
noncomputable def energy (n : ℕ) (u v : ℝ) : ℝ :=
  Real.sqrt (energySq n u v)
theorem energySq_nonneg (n : ℕ) (u v : ℝ) : 0 ≤ energySq n u v :=
  Finset.sum_nonneg (fun i _ => sq_nonneg (primitive n u v i))
theorem energy_square (n : ℕ) (u v : ℝ) :
    energy n u v ^ 2 = energySq n u v :=
  Real.sq_sqrt (energySq_nonneg n u v)
theorem energy_zero (n : ℕ) (u v : ℝ) :
    energy n u v = 0 ↔ ∀ i : Primitive n, primitive n u v i = 0 := by
  classical
  constructor
  · intro h i
    have hs := energy_square n u v
    rw [h, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hs
    have hi : (primitive n u v i)^2 ≤ energySq n u v := by
      unfold energySq
      exact Finset.single_le_sum (fun j _ => sq_nonneg (primitive n u v j)) (Finset.mem_univ i)
    rw [← hs] at hi
    nlinarith [sq_nonneg (primitive n u v i)]
  · intro h
    unfold energy energySq
    simp [h]
theorem energy_zero_field (n : ℕ) (u v : ℝ) (h : energy n u v = 0) :
    (∑ d ∈ depths n, actualChannel n d u v) = 0 := by
  rw [← primitive_sum n u v]
  simp [(energy_zero n u v).mp h]
#print axioms energySq_nonneg
#print axioms energy_square
#print axioms energy_zero
#print axioms energy_zero_field
end SignalY.SetspacePrimitiveEnergy
