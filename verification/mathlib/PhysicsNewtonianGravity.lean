import PhysicsRadialPotential
import PhysicsTwoBodyMomentum
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! PDF §8.9, pp. 343–344 (printed pp. 267–268).
The Newtonian potential and two-body equations are supplied. -/
namespace SignalY.PhysicsNewtonianGravity

open SignalY.PhysicsRadialPotential SignalY.PhysicsTwoBodyMomentum
open scoped Matrix

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def profile (k ρ : ℝ) : ℝ := -k / ρ

noncomputable def potential (G mA mB : ℝ) (r : E) : ℝ :=
  profile (G * mA * mB) ‖r‖

theorem profile_derivative (k : ℝ) {ρ : ℝ} (nonzero : ρ ≠ 0) :
    HasDerivAt (profile k) (k / ρ ^ 2) ρ := by
  have h : HasDerivAt (fun x => -k * x⁻¹) ((-k) * (-(ρ ^ 2)⁻¹)) ρ :=
    (hasDerivAt_inv nonzero).const_mul (-k)
  unfold profile
  simpa only [div_eq_mul_inv, neg_mul, mul_neg, neg_neg] using h

theorem potential_derivative (G mA mB : ℝ) {r : E} (nonzero : r ≠ 0) :
    HasFDerivAt (potential G mA mB)
      (innerSL ℝ ((G * mA * mB / ‖r‖ ^ 3) • r)) r := by
  have radius : ‖r‖ ≠ 0 := ne_of_gt (norm_pos_iff.mpr nonzero)
  have h := radial_derivative nonzero (profile_derivative (G * mA * mB) radius)
  have coeff : G * mA * mB / ‖r‖ ^ 2 / ‖r‖ = G * mA * mB / ‖r‖ ^ 3 := by
    field_simp
  rw [coeff] at h
  exact h

theorem potential_gradient_exact {G mA mB : ℝ} {r g : E} (nonzero : r ≠ 0)
    (gradient : HasFDerivAt (potential G mA mB) (innerSL ℝ g) r) :
    g = (G * mA * mB / ‖r‖ ^ 3) • r := by
  have radius : ‖r‖ ≠ 0 := ne_of_gt (norm_pos_iff.mpr nonzero)
  have h := radial_gradient_parallel nonzero (profile_derivative (G * mA * mB) radius) gradient
  have coeff : G * mA * mB / ‖r‖ ^ 2 / ‖r‖ = G * mA * mB / ‖r‖ ^ 3 := by
    field_simp
  rwa [coeff] at h

theorem inverse_square_acceleration {G mA mB : ℝ} {r g aA aB : E}
    (massA : 0 < mA) (massB : 0 < mB) (nonzero : r ≠ 0)
    (gradient : HasFDerivAt (potential G mA mB) (innerSL ℝ g) r)
    (forceA : mA • aA = g) (forceB : mB • aB = -g) :
    aB - aA = (-(G * (mA + mB) / ‖r‖ ^ 3)) • r := by
  have total : mA + mB ≠ 0 := ne_of_gt (add_pos massA massB)
  have μpos : 0 < reducedMass mA mB := div_pos (mul_pos massA massB) (add_pos massA massB)
  have radius : ‖r‖ ≠ 0 := ne_of_gt (norm_pos_iff.mpr nonzero)
  have coeff : (reducedMass mA mB)⁻¹ * -(G * mA * mB / ‖r‖ ^ 3) =
      -(G * (mA + mB) / ‖r‖ ^ 3) := by
    unfold reducedMass
    field_simp [ne_of_gt massA, ne_of_gt massB, total, radius]
  calc
    aB - aA = (reducedMass mA mB)⁻¹ • (reducedMass mA mB • (aB - aA)) := by
      rw [smul_smul, inv_mul_cancel₀ (ne_of_gt μpos), one_smul]
    _ = (reducedMass mA mB)⁻¹ • (-g) := by rw [relative_acceleration total forceA forceB]
    _ = _ := by
      rw [potential_gradient_exact nonzero gradient, ← neg_smul, smul_smul, coeff]

theorem inverse_square_magnitude {G mA mB : ℝ} {r : E}
    (gravity : 0 ≤ G) (massA : 0 < mA) (massB : 0 < mB) (nonzero : r ≠ 0) :
    ‖(-(G * (mA + mB) / ‖r‖ ^ 3)) • r‖ = G * (mA + mB) / ‖r‖ ^ 2 := by
  have radius : 0 < ‖r‖ := norm_pos_iff.mpr nonzero
  have scale : 0 ≤ G * (mA + mB) / ‖r‖ ^ 3 :=
    div_nonneg (mul_nonneg gravity (add_pos massA massB).le) (pow_nonneg radius.le 3)
  rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg scale]
  field_simp [ne_of_gt radius]

theorem gravity_central_torque_zero {G mA mB : ℝ} {r g : EuclideanSpace ℝ (Fin 3)}
    (nonzero : r ≠ 0) (gradient : HasFDerivAt (potential G mA mB) (innerSL ℝ g) r) :
    (fun i => r i) ⨯₃ (fun i => g i) = 0 := by
  have radius : ‖r‖ ≠ 0 := ne_of_gt (norm_pos_iff.mpr nonzero)
  exact radial_torque_zero nonzero (profile_derivative (G * mA * mB) radius) gradient

/- Lean totalizes division, so a bare formula evaluates at zero.
This value is not a prediction: every force theorem above requires r ≠ 0. -/
omit [InnerProductSpace ℝ E] in
theorem totalized_value_is_not_collision_evidence (G mA mB : ℝ) :
    potential G mA mB (0 : E) = 0 := by simp [potential, profile]

end SignalY.PhysicsNewtonianGravity

#print axioms SignalY.PhysicsNewtonianGravity.profile_derivative
#print axioms SignalY.PhysicsNewtonianGravity.potential_derivative
#print axioms SignalY.PhysicsNewtonianGravity.potential_gradient_exact
#print axioms SignalY.PhysicsNewtonianGravity.inverse_square_acceleration
#print axioms SignalY.PhysicsNewtonianGravity.inverse_square_magnitude
#print axioms SignalY.PhysicsNewtonianGravity.gravity_central_torque_zero
#print axioms SignalY.PhysicsNewtonianGravity.totalized_value_is_not_collision_evidence
