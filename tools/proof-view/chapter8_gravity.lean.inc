namespace SignalY.ProofView.Chapter8Gravity

open SignalY.PhysicsNewtonianGravity

def separation (b : ℝ) : ℝ := b - 0
def admissible (b : ℝ) : Prop := separation b ≠ 0

noncomputable def gradient (r : ℝ) : ℝ := (1 / ‖r‖ ^ 3) • r

theorem signed_acceleration (b : ℝ) (h : admissible b) :
    (-gradient (separation b)) - gradient (separation b) =
      (-(2 / ‖separation b‖ ^ 3)) • separation b := by
  have hd : HasFDerivAt (potential 1 1 1) (innerSL ℝ (gradient (separation b))) (separation b) := by
    simpa [gradient] using potential_derivative (1 : ℝ) 1 1 h
  have hr := inverse_square_acceleration (mA := (1 : ℝ)) (mB := 1)
    (aA := gradient (separation b)) (aB := -gradient (separation b))
    (by norm_num) (by norm_num) h hd (by simp) (by simp)
  convert hr using 1; norm_num

theorem two_snapshots :
    admissible 1 ∧ admissible 2 ∧
    (-gradient (separation 1)) - gradient (separation 1) = -2 ∧
    (-gradient (separation 2)) - gradient (separation 2) = -(1/2 : ℝ) := by
  have h1 : admissible 1 := by norm_num [admissible, separation]
  have h2 : admissible 2 := by norm_num [admissible, separation]
  exact ⟨h1, h2,
    by simpa [separation, Real.norm_eq_abs, smul_eq_mul] using signed_acceleration 1 h1,
    by convert signed_acceleration 2 h2 using 1;
        norm_num [separation, Real.norm_eq_abs, smul_eq_mul]⟩

theorem doubling_quarters (b : ℝ) (_h : admissible b) :
    2 / ‖separation (2 * b)‖ ^ 2 = (2 / ‖separation b‖ ^ 2) / 4 := by
  simp only [separation, sub_zero]
  rw [norm_mul]
  norm_num [Real.norm_eq_abs, div_eq_mul_inv, mul_pow, mul_inv_rev]
  ring

theorem magnitude_loses_direction :
    (-(2 / ‖separation (-1)‖ ^ 3)) • separation (-1) = (2 : ℝ) ∧
    (2 : ℝ) / ‖separation (-1)‖ ^ 2 = 2 / ‖separation 1‖ ^ 2 := by
  norm_num [separation, Real.norm_eq_abs, smul_eq_mul]

theorem collision_excluded : ¬ admissible 0 := by simp [admissible, separation]

end SignalY.ProofView.Chapter8Gravity

#print axioms SignalY.ProofView.Chapter8Gravity.signed_acceleration
#print axioms SignalY.ProofView.Chapter8Gravity.two_snapshots
#print axioms SignalY.ProofView.Chapter8Gravity.doubling_quarters
#print axioms SignalY.ProofView.Chapter8Gravity.magnitude_loses_direction
#print axioms SignalY.ProofView.Chapter8Gravity.collision_excluded
#eval "SY_CH8_GRAVITY_LIVE_OK"
