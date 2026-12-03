import SetspaceMasterTrace
namespace SignalY.SetspaceTraceNorm
open SignalY.SetspaceMasterTrace
theorem convergence_region (w z : ℂ) (h : 1 + |z.re| < w.re) :
    1 < (w-z).re ∧ 1 < (w+z).re := by
  have h1 := le_abs_self z.re
  have h2 := neg_le_abs z.re
  simp only [Complex.sub_re, Complex.add_re]
  constructor <;> linarith
theorem power_norm (n : ℕ) (s : ℂ) :
    ‖power n s‖ = Real.exp (s.re * Real.log (n : ℝ)) := by
  unfold power
  rw [Complex.norm_exp]
  congr 1
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
theorem coefficient_norm (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) (w z : ℂ) :
    ‖SetspaceDivisorCharacter.weight (a*b) a (2*z) * power (a*b) (-w)‖ =
      Real.exp (-(w-z).re * Real.log (a : ℝ)) *
      Real.exp (-(w+z).re * Real.log (b : ℝ)) := by
  rw [coefficient a b ha hb w z, norm_mul, power_norm, power_norm]
  simp only [Complex.neg_re]
#print axioms convergence_region
#print axioms power_norm
#print axioms coefficient_norm
end SignalY.SetspaceTraceNorm
