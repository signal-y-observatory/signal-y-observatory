namespace SignalY.ProofView.Chapter8Orbit

open SignalY.PhysicsEffectivePotential
open SignalY.PhysicsSweptArea (polar polarVelocity)
open SignalY.PhysicsAngularMomentum (angular)
open scoped Matrix

theorem locked_parameters (t : ℝ) :
    SignalY.PhysicsTwoBodyMomentum.reducedMass 1 1 = 1/2 ∧
    angular (1/2) (circle 2 (1/2) t) (circleVelocity 2 (1/2) t) = ![0, 0, 1] := by
  constructor
  · norm_num [SignalY.PhysicsTwoBodyMomentum.reducedMass]
  · unfold circle circleVelocity
    rw [polar_angular_on_normal]
    norm_num

theorem minimum_and_equality (x : ℝ) (hx : 0 < x) :
    effective (1/2) 1 1 2 ≤ effective (1/2) 1 1 x ∧
    (effective (1/2) 1 1 x = effective (1/2) 1 1 2 ↔ x = 2) := by
  have h := effective_gap (μ := (1/2 : ℝ)) (jSq := 1) (k := 1)
    (by norm_num) (by norm_num) (by norm_num) hx
  have hr : circularRadius (1/2) 1 1 = 2 := by norm_num [circularRadius]
  rw [hr] at h
  have c : 1 / (2 * (1/2 : ℝ)) = 1 := by norm_num
  rw [c, one_mul] at h
  refine ⟨by linarith [sq_nonneg (x⁻¹ - (2 : ℝ)⁻¹)], ⟨?_, ?_⟩⟩
  · intro he
    have hz : (x⁻¹ - (2 : ℝ)⁻¹) ^ 2 = 0 := by linarith
    have hi : x⁻¹ = (2 : ℝ)⁻¹ := by
      have hs : (x⁻¹ - (2 : ℝ)⁻¹) = 0 := by simpa only [pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)] using hz
      exact sub_eq_zero.mp hs
    simpa using congrArg (fun y : ℝ => y⁻¹) hi
  · rintro rfl
    rfl

theorem energy_readouts :
    effective (1/2) 1 1 1 = 0 ∧ effective (1/2) 1 1 2 = -(1/4 : ℝ) ∧
    effective (1/2) 1 1 4 = -(3/16 : ℝ) := by norm_num [effective]

theorem trajectory_follows_gravity (t : ℝ) :
    HasDerivAt (circle 2 (1/2)) (circleVelocity 2 (1/2) t) t ∧
    HasDerivAt (circleVelocity 2 (1/2))
      (-(2 / (Real.sqrt (euclideanSq (circle 2 (1/2) t))) ^ 3) • circle 2 (1/2) t) t := by
  exact ⟨circle_velocity 2 (1/2) t, circle_satisfies_inverse_square (by norm_num) (by norm_num) t⟩

theorem same_radius_different_displacements :
    (∀ t, Real.sqrt (euclideanSq (circle 2 (1/2) t)) = 2) ∧
    circle 2 (1/2) 0 = ![2, 0, 0] ∧ circle 2 (1/2) (2 * Real.pi) = ![-2, 0, 0] := by
  have hphase : (1/2 : ℝ) * (2 * Real.pi) = Real.pi := by ring
  exact ⟨circle_radius (by norm_num) (1/2),
    by funext i; fin_cases i <;> norm_num [circle, polar],
    by funext i; fin_cases i <;> norm_num [circle, polar, hphase, Real.cos_pi, Real.sin_pi]⟩

end SignalY.ProofView.Chapter8Orbit

#print axioms SignalY.ProofView.Chapter8Orbit.locked_parameters
#print axioms SignalY.ProofView.Chapter8Orbit.minimum_and_equality
#print axioms SignalY.ProofView.Chapter8Orbit.energy_readouts
#print axioms SignalY.ProofView.Chapter8Orbit.trajectory_follows_gravity
#print axioms SignalY.ProofView.Chapter8Orbit.same_radius_different_displacements
#eval "SY_CH8_ORBIT_LIVE_OK"
