import PhysicsSweptArea
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-! PDF §8.9, p. 344 (printed p. 268). Use the same oriented plane and polar
velocity as the checked angular momentum calculation. -/
namespace SignalY.PhysicsEffectivePotential

open SignalY.PhysicsAngularMomentum SignalY.PhysicsSweptArea

def euclideanSq (v : Vec) : ℝ := v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2

noncomputable def effective (μ jSq k ρ : ℝ) : ℝ :=
  jSq / (2 * μ * ρ ^ 2) - k / ρ

noncomputable def circularRadius (μ jSq k : ℝ) : ℝ := jSq / (μ * k)

theorem polar_speed_split (ρ θ dρ ω : ℝ) :
    euclideanSq (polarVelocity ρ θ dρ ω) = dρ ^ 2 + ρ ^ 2 * ω ^ 2 := by
  calc
    _ = (dρ ^ 2 + ρ ^ 2 * ω ^ 2) * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by
      change (dρ * Real.cos θ - ρ * (Real.sin θ * ω)) ^ 2 +
        (dρ * Real.sin θ + ρ * (Real.cos θ * ω)) ^ 2 + (0 : ℝ) ^ 2 = _
      ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq, mul_one]

theorem polar_angular_on_normal (μ ρ θ dρ ω : ℝ) :
    angular μ (polar ρ θ) (polarVelocity ρ θ dρ ω) = ![0, 0, μ * ρ ^ 2 * ω] := by
  funext i
  fin_cases i
  · simp [angular, polar, polarVelocity, cross_apply]
  · simp [angular, polar, polarVelocity, cross_apply]
  · exact polar_angular μ ρ θ dρ ω

theorem radial_energy_split {μ ρ : ℝ} (_mass : μ ≠ 0) (radius : ρ ≠ 0)
    (θ dρ ω k : ℝ) :
    μ / 2 * euclideanSq (polarVelocity ρ θ dρ ω) - k / ρ =
      μ / 2 * dρ ^ 2 +
        effective μ (euclideanSq (angular μ (polar ρ θ) (polarVelocity ρ θ dρ ω))) k ρ := by
  rw [polar_speed_split, polar_angular_on_normal]
  simp [effective, euclideanSq]
  field_simp
  ring

/-- Completing the square in reciprocal radius proves the global minimum
on positive radii, not simply a stationary point. -/
theorem effective_gap {μ jSq k ρ : ℝ} (mass : 0 < μ) (angularSq : 0 < jSq)
    (_attraction : 0 < k) (radius : 0 < ρ) :
    effective μ jSq k ρ - effective μ jSq k (circularRadius μ jSq k) =
      jSq / (2 * μ) * (ρ⁻¹ - (circularRadius μ jSq k)⁻¹) ^ 2 := by
  unfold effective circularRadius
  field_simp [mass.ne', angularSq.ne', _attraction.ne', radius.ne']
  ring

theorem effective_minimum {μ jSq k ρ : ℝ} (mass : 0 < μ) (angularSq : 0 < jSq)
    (attraction : 0 < k) (radius : 0 < ρ) :
    effective μ jSq k (circularRadius μ jSq k) ≤ effective μ jSq k ρ := by
  apply sub_nonneg.mp
  rw [effective_gap mass angularSq attraction radius]
  exact mul_nonneg (div_nonneg angularSq.le (by positivity)) (sq_nonneg _)

theorem balance_matches_minimum {μ ρ ω k : ℝ} (mass : μ ≠ 0) (attraction : k ≠ 0)
    (balance : μ * ρ ^ 3 * ω ^ 2 = k) :
    circularRadius μ ((μ * ρ ^ 2 * ω) ^ 2) k = ρ := by
  unfold circularRadius
  apply (div_eq_iff (mul_ne_zero mass attraction)).mpr
  rw [← balance]
  ring

noncomputable def circle (ρ ω t : ℝ) : Vec := polar ρ (ω * t)

noncomputable def circleVelocity (ρ ω t : ℝ) : Vec :=
  polarVelocity ρ (ω * t) 0 ω

theorem circle_radius {ρ : ℝ} (radius : 0 ≤ ρ) (ω t : ℝ) :
    Real.sqrt (euclideanSq (circle ρ ω t)) = ρ := by
  have sq : euclideanSq (circle ρ ω t) = ρ ^ 2 := by
    calc
      _ = ρ ^ 2 * (Real.sin (ω * t) ^ 2 + Real.cos (ω * t) ^ 2) := by
        change (ρ * Real.cos (ω * t)) ^ 2 + (ρ * Real.sin (ω * t)) ^ 2 + (0 : ℝ) ^ 2 = _
        ring
      _ = _ := by rw [Real.sin_sq_add_cos_sq, mul_one]
  rw [sq, Real.sqrt_sq radius]

theorem circle_velocity (ρ ω t : ℝ) :
    HasDerivAt (circle ρ ω) (circleVelocity ρ ω t) t := by
  have phase : HasDerivAt (fun y : ℝ => ω * y) ω t := by
    have h : HasDerivAt (fun y : ℝ => ω * y) (ω * 1) t := (hasDerivAt_id t).const_mul ω
    rwa [mul_one] at h
  exact hasDerivWithinAt_univ.mp
    (polar_velocity (hasDerivWithinAt_const t Set.univ ρ) phase.hasDerivWithinAt)

theorem circle_acceleration (ρ ω t : ℝ) :
    HasDerivAt (circleVelocity ρ ω) (-(ω ^ 2) • circle ρ ω t) t := by
  have phase : HasDerivAt (fun y : ℝ => ω * y) ω t := by
    have h : HasDerivAt (fun y : ℝ => ω * y) (ω * 1) t := (hasDerivAt_id t).const_mul ω
    rwa [mul_one] at h
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · have h : HasDerivAt (fun y => -(ρ * ω) * Real.sin (ω * y))
        (-(ρ * ω) * (Real.cos (ω * t) * ω)) t := phase.sin.const_mul _
    have lhs : (fun y => circleVelocity ρ ω y 0) = fun y => -(ρ * ω) * Real.sin (ω * y) := by
      funext y
      simp [circleVelocity, polarVelocity]
      ring
    change HasDerivAt (fun y => circleVelocity ρ ω y 0)
      ((-(ω ^ 2) • circle ρ ω t) 0) t
    rw [lhs]
    convert h using 1
    simp [circle, polar]
    ring
  · have h : HasDerivAt (fun y => (ρ * ω) * Real.cos (ω * y))
        ((ρ * ω) * (-Real.sin (ω * t) * ω)) t := phase.cos.const_mul _
    have lhs : (fun y => circleVelocity ρ ω y 1) = fun y => (ρ * ω) * Real.cos (ω * y) := by
      funext y
      simp [circleVelocity, polarVelocity]
      ring
    change HasDerivAt (fun y => circleVelocity ρ ω y 1)
      ((-(ω ^ 2) • circle ρ ω t) 1) t
    rw [lhs]
    convert h using 1
    simp [circle, polar]
    ring
  · simpa [circleVelocity, polarVelocity, circle, polar] using hasDerivAt_const t (0 : ℝ)

theorem circle_satisfies_inverse_square {ρ ω gm : ℝ} (radius : 0 < ρ)
    (balance : ω ^ 2 = gm / ρ ^ 3) (t : ℝ) :
    HasDerivAt (circleVelocity ρ ω)
      (-(gm / (Real.sqrt (euclideanSq (circle ρ ω t))) ^ 3) • circle ρ ω t) t := by
  rw [circle_radius radius.le, ← balance]
  exact circle_acceleration ρ ω t

theorem circle_constant_radius_but_not_fixed {ρ ω : ℝ} (radius : 0 < ρ) (spin : ω ≠ 0) :
    (∀ t, Real.sqrt (euclideanSq (circle ρ ω t)) = ρ) ∧
    circle ρ ω 0 ≠ circle ρ ω (Real.pi / ω) := by
  refine ⟨circle_radius radius.le ω, ?_⟩
  have phase : ω * (Real.pi / ω) = Real.pi := by field_simp
  intro same
  have coord := congrFun same (0 : Fin 3)
  simp [circle, polar, phase] at coord
  linarith

end SignalY.PhysicsEffectivePotential

#print axioms SignalY.PhysicsEffectivePotential.polar_speed_split
#print axioms SignalY.PhysicsEffectivePotential.polar_angular_on_normal
#print axioms SignalY.PhysicsEffectivePotential.radial_energy_split
#print axioms SignalY.PhysicsEffectivePotential.effective_gap
#print axioms SignalY.PhysicsEffectivePotential.effective_minimum
#print axioms SignalY.PhysicsEffectivePotential.balance_matches_minimum
#print axioms SignalY.PhysicsEffectivePotential.circle_radius
#print axioms SignalY.PhysicsEffectivePotential.circle_velocity
#print axioms SignalY.PhysicsEffectivePotential.circle_acceleration
#print axioms SignalY.PhysicsEffectivePotential.circle_satisfies_inverse_square
#print axioms SignalY.PhysicsEffectivePotential.circle_constant_radius_but_not_fixed
