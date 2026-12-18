import PhysicsAngularMomentum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp

/-! PDF §8.8, p. 343: signed planar area in a supplied oriented chart. -/
namespace SignalY.PhysicsSweptArea

open SignalY.PhysicsAngularMomentum
open scoped Matrix Interval

noncomputable def polar (ρ θ : ℝ) : Vec :=
  ![ρ * Real.cos θ, ρ * Real.sin θ, 0]

noncomputable def polarVelocity (ρ θ dρ ω : ℝ) : Vec :=
  ![dρ * Real.cos θ - ρ * (Real.sin θ * ω),
    dρ * Real.sin θ + ρ * (Real.cos θ * ω), 0]

def wedge (r v : Vec) : ℝ := r 0 * v 1 - r 1 * v 0

noncomputable def triangle (p : ℝ → Vec) (start finish : ℝ) : ℝ :=
  wedge (p start) (p finish) / 2

theorem polar_velocity {ρ θ : ℝ → ℝ} {dρ ω : ℝ} {s : Set ℝ} {t : ℝ}
    (hρ : HasDerivWithinAt ρ dρ s t) (hθ : HasDerivWithinAt θ ω s t) :
    HasDerivWithinAt (fun u => polar (ρ u) (θ u))
      (polarVelocity (ρ t) (θ t) dρ ω) s t := by
  apply hasDerivWithinAt_pi.mpr
  intro i
  fin_cases i
  · have d := hρ.mul hθ.cos
    change HasDerivWithinAt (fun u => ρ u * Real.cos (θ u)) _ s t at d
    simpa [polar, polarVelocity, sub_eq_add_neg, mul_neg, neg_mul, mul_comm, mul_left_comm] using d
  · have d := hρ.mul hθ.sin
    change HasDerivWithinAt (fun u => ρ u * Real.sin (θ u)) _ s t at d
    simpa [polar, polarVelocity, mul_comm, mul_left_comm] using d
  · simpa [polar, polarVelocity] using hasDerivWithinAt_const t s (0 : ℝ)

theorem polar_wedge (ρ θ dρ ω : ℝ) :
    wedge (polar ρ θ) (polarVelocity ρ θ dρ ω) = ρ ^ 2 * ω := by
  calc
    _ = ρ ^ 2 * ω * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by
      change (ρ * Real.cos θ) * (dρ * Real.sin θ + ρ * (Real.cos θ * ω)) -
        (ρ * Real.sin θ) * (dρ * Real.cos θ - ρ * (Real.sin θ * ω)) = _
      ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq, mul_one]

theorem angular_third (μ : ℝ) (r v : Vec) : (angular μ r v) 2 = μ * wedge r v := by
  simp [angular, cross_apply, wedge]

theorem polar_angular (μ ρ θ dρ ω : ℝ) :
    (angular μ (polar ρ θ) (polarVelocity ρ θ dρ ω)) 2 = μ * ρ ^ 2 * ω := by
  rw [angular_third, polar_wedge, mul_assoc]

theorem local_signed_area_rate {p : ℝ → Vec} {v : Vec} {s : Set ℝ} {t : ℝ}
    (hp : HasDerivWithinAt p v s t) :
    HasDerivWithinAt (triangle p t) (wedge (p t) v / 2) s t := by
  have h := hasDerivWithinAt_pi.mp hp
  have d : HasDerivWithinAt (fun u => (p t 0 * p u 1 - p t 1 * p u 0) / 2)
      ((p t 0 * v 1 - p t 1 * v 0) / 2) s t :=
    (((h 1).const_mul (p t 0)).sub ((h 0).const_mul (p t 1))).div_const 2
  exact d

theorem area_rate_from_angular {p : ℝ → Vec} {v : Vec} {s : Set ℝ} {t μ : ℝ}
    (mass : μ ≠ 0) (hp : HasDerivWithinAt p v s t) :
    HasDerivWithinAt (triangle p t) ((angular μ (p t) v) 2 / (2 * μ)) s t := by
  have h := local_signed_area_rate hp
  rw [show (angular μ (p t) v) 2 / (2 * μ) = wedge (p t) v / 2 by
    rw [angular_third]; field_simp]
  exact h

def reverseOrientation (r : Vec) : Vec := ![r 1, r 0, r 2]

theorem orientation_reverses_sign (r v : Vec) :
    wedge (reverseOrientation r) (reverseOrientation v) = -wedge r v := by
  simp [wedge, reverseOrientation]

theorem zero_radius_does_not_recover_angle (θ φ : ℝ) : polar 0 θ = polar 0 φ := by
  simp [polar]

noncomputable def swept (p v : ℝ → Vec) (a b : ℝ) : ℝ :=
  ∫ t in a..b, wedge (p t) (v t) / 2

theorem constant_angular_component_sweeps (p v : ℝ → Vec) {μ j a b : ℝ}
    (mass : μ ≠ 0) (held : ∀ t ∈ Set.uIcc a b, (angular μ (p t) (v t)) 2 = j) :
    swept p v a b = (b - a) * (j / (2 * μ)) := by
  unfold swept
  calc
    _ = ∫ _ in a..b, j / (2 * μ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      have h := held t ht
      rw [angular_third] at h
      rw [← h]
      field_simp
    _ = _ := by simp [intervalIntegral.integral_const, smul_eq_mul, mul_div_assoc]

end SignalY.PhysicsSweptArea

#print axioms SignalY.PhysicsSweptArea.polar_velocity
#print axioms SignalY.PhysicsSweptArea.polar_wedge
#print axioms SignalY.PhysicsSweptArea.angular_third
#print axioms SignalY.PhysicsSweptArea.polar_angular
#print axioms SignalY.PhysicsSweptArea.local_signed_area_rate
#print axioms SignalY.PhysicsSweptArea.area_rate_from_angular
#print axioms SignalY.PhysicsSweptArea.orientation_reverses_sign
#print axioms SignalY.PhysicsSweptArea.zero_radius_does_not_recover_angle
#print axioms SignalY.PhysicsSweptArea.constant_angular_component_sweeps
