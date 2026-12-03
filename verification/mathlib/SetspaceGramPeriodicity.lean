import SetspaceGramBoundary
namespace SignalY.SetspaceGramPeriodicity
open SignalY.SetspaceFieldChannels
theorem sine_shift (theta mu : ℝ) (k : ℤ) :
    Real.sin (theta + (k : ℝ) * (2 * Real.pi) + mu) = Real.sin (theta + mu) := by
  rw [show theta + (k : ℝ) * (2 * Real.pi) + mu =
    theta + mu + (k : ℝ) * (2 * Real.pi) by ring]
  exact Real.sin_add_int_mul_two_pi _ _
theorem harmonic_shift (p : ℕ) (theta mu : ℝ) (k : ℤ) :
    Real.cos ((p : ℝ) * (theta + (k : ℝ) * (2 * Real.pi)) - mu) =
      Real.cos ((p : ℝ) * theta - mu) := by
  rw [show (p : ℝ) * (theta + (k : ℝ) * (2 * Real.pi)) - mu =
    (p : ℝ) * theta - mu + ((p : ℤ) * k : ℤ) * (2 * Real.pi) by push_cast; ring]
  exact Real.cos_add_int_mul_two_pi _ _
theorem parity_shift (even : Bool) (u rx r theta mu : ℝ) (k : ℤ) :
    parity even u rx r (theta + (k : ℝ) * (2 * Real.pi)) mu =
    parity even u rx r theta mu := by
  cases even <;> simp [parity, sine_shift]
#print axioms sine_shift
#print axioms harmonic_shift
#print axioms parity_shift
end SignalY.SetspaceGramPeriodicity
