import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic
namespace SignalY.SetspaceFieldChannels
noncomputable def gaussian (r : ℝ) := Real.exp (-(r^2))
noncomputable def parity (even : Bool) (u rx r theta mu : ℝ) :=
  if even then gaussian rx + gaussian (rx-1)
  else u * gaussian rx + Real.sin (theta+mu) * gaussian (r-1)
noncomputable def phase (n : ℕ) (mu r : ℝ) :=
  Real.cos (Real.log n + mu) * gaussian r
theorem gaussian_bound (r : ℝ) : |gaussian r| ≤ 1 := by
  unfold gaussian
  rw [abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg r])
theorem parity_bound (e : Bool) (u rx r theta mu : ℝ) (hu : |u| ≤ 1) :
    |parity e u rx r theta mu| ≤ 2 := by
  have hmul (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a*b| ≤ 1 := by
    rw [abs_mul]
    exact mul_le_one₀ ha (abs_nonneg _) hb
  cases e
  · simp only [parity, Bool.false_eq_true, if_false]
    exact (abs_add_le _ _).trans (by
      linarith [hmul u (gaussian rx) hu (gaussian_bound rx),
        hmul (Real.sin (theta+mu)) (gaussian (r-1)) (Real.abs_sin_le_one _) (gaussian_bound _)])
  · simp only [parity, if_true]
    exact (abs_add_le _ _).trans (by linarith [gaussian_bound rx, gaussian_bound (rx-1)])
theorem phase_bound (n : ℕ) (mu r : ℝ) : |phase n mu r| ≤ 1 := by
  unfold phase
  rw [abs_mul]
  exact mul_le_one₀ (Real.abs_cos_le_one _) (abs_nonneg _) (gaussian_bound _)
#print axioms gaussian_bound
#print axioms parity_bound
#print axioms phase_bound
end SignalY.SetspaceFieldChannels
