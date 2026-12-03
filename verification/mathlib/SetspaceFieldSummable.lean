import SetspaceFieldBound
import SetspaceTraceSummable
namespace SignalY.SetspaceFieldSummable
open SignalY.SetspaceMasterTrace SignalY.SetspaceTraceSummable
theorem field_absolute (F : ℕ → ℝ) (s : ℂ)
    (hs : 1 < s.re) (hF : ∀ n, |F n| ≤ 10) :
    Summable (fun n : ℕ => ‖(F n : ℂ) * power (n+1) (-s)‖) := by
  have h := (single_norm s hs).mul_left (10 : ℝ)
  apply h.of_nonneg_of_le
  · intro n
    exact norm_nonneg _
  · intro n
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hF n) (norm_nonneg _)
theorem field_summable (F : ℕ → ℝ) (s : ℂ)
    (hs : 1 < s.re) (hF : ∀ n, |F n| ≤ 10) :
    Summable (fun n : ℕ => (F n : ℂ) * power (n+1) (-s)) :=
  (field_absolute F s hs hF).of_norm
#print axioms field_absolute
#print axioms field_summable
end SignalY.SetspaceFieldSummable
