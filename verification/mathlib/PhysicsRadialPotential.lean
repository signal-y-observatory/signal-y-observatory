import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! PDF §8.8, p. 343 (printed p. 267). The force direction comes from the
derivative of the supplied radial potential, not from the affine relation. -/
namespace SignalY.PhysicsRadialPotential

open scoped Matrix

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem norm_derivative_away_from_origin {r : E} (nonzero : r ≠ 0) :
    HasFDerivAt (fun x : E => ‖x‖) (‖r‖⁻¹ • innerSL ℝ r) r := by
  have radius : ‖r‖ ≠ 0 := ne_of_gt (norm_pos_iff.mpr nonzero)
  have deriv := (hasStrictFDerivAt_norm_sq r).hasFDerivAt.sqrt (pow_ne_zero 2 radius)
  simp only [Real.sqrt_sq (norm_nonneg _)] at deriv
  have coeff : (1 / (2 * ‖r‖) : ℝ) • (2 • innerSL ℝ r) = ‖r‖⁻¹ • innerSL ℝ r := by
    ext y
    simp [two_smul, innerSL_apply_apply]
    field_simp
    ring
  rwa [coeff] at deriv

theorem radial_derivative {U : ℝ → ℝ} {r : E} {slope : ℝ}
    (nonzero : r ≠ 0) (profile : HasDerivAt U slope ‖r‖) :
    HasFDerivAt (fun x => U ‖x‖) (innerSL ℝ ((slope / ‖r‖) • r)) r := by
  have deriv := profile.comp_hasFDerivAt r (norm_derivative_away_from_origin nonzero)
  have L : slope • (‖r‖⁻¹ • innerSL ℝ r) = innerSL ℝ ((slope / ‖r‖) • r) := by
    ext y
    simp [innerSL_apply_apply, div_eq_mul_inv, mul_assoc]
  change HasFDerivAt (fun x => U ‖x‖) _ r at deriv
  rwa [L] at deriv

theorem radial_gradient_parallel {U : ℝ → ℝ} {r g : E} {slope : ℝ}
    (nonzero : r ≠ 0) (profile : HasDerivAt U slope ‖r‖)
    (gradient : HasFDerivAt (fun x => U ‖x‖) (innerSL ℝ g) r) :
    g = (slope / ‖r‖) • r := by
  let q : E := (slope / ‖r‖) • r
  have maps : innerSL ℝ g = innerSL ℝ q :=
    gradient.fderiv.symm.trans (radial_derivative nonzero profile).fderiv
  have equal : inner ℝ g (g - q) = inner ℝ q (g - q) :=
    congrArg (fun L : E →L[ℝ] ℝ => L (g - q)) maps
  have zero : inner ℝ (g - q) (g - q) = 0 := by
    rw [inner_sub_left]
    exact sub_eq_zero.mpr equal
  exact sub_eq_zero.mp (inner_self_eq_zero.mp zero)

theorem radial_torque_zero {U : ℝ → ℝ} {r g : EuclideanSpace ℝ (Fin 3)} {slope : ℝ}
    (nonzero : r ≠ 0) (profile : HasDerivAt U slope ‖r‖)
    (gradient : HasFDerivAt (fun x => U ‖x‖) (innerSL ℝ g) r) :
    (fun i => r i) ⨯₃ (fun i => g i) = 0 := by
  rw [radial_gradient_parallel nonzero profile gradient]
  change (fun i => r i) ⨯₃ ((slope / ‖r‖) • (fun i => r i)) = 0
  rw [map_smul, cross_self, smul_zero]

/-- If a radial potential is differentiable at zero, evenness forces its derivative
to vanish. This does not claim all radial profiles compose differentiably there. -/
theorem radial_differentiable_at_origin_implies_zero {U : ℝ → ℝ} {D : E →L[ℝ] ℝ}
    (deriv : HasFDerivAt (fun x => U ‖x‖) D (0 : E)) : D = 0 := by
  have negate : HasFDerivAt (fun y : E => -y) (-ContinuousLinearMap.id ℝ E) 0 :=
    (hasFDerivAt_id (0 : E)).neg
  have atNeg : HasFDerivAt (fun x => U ‖x‖) D (-(0 : E)) := by simpa using deriv
  have other : HasFDerivAt (fun x => U ‖x‖) (-D) (0 : E) := by
    simpa only [Function.comp_def, norm_neg, ContinuousLinearMap.comp_neg,
      ContinuousLinearMap.comp_id] using atNeg.comp (0 : E) negate
  have maps : D = -D := deriv.fderiv.symm.trans other.fderiv
  ext x
  have value := congrArg (fun L : E →L[ℝ] ℝ => L x) maps
  change D x = -D x at value
  change D x = 0
  linarith

theorem squared_radius_is_smooth_at_origin :
    HasFDerivAt (fun r : E => ‖r‖ ^ 2) (0 : E →L[ℝ] ℝ) (0 : E) := by
  simpa using (hasStrictFDerivAt_norm_sq (0 : E)).hasFDerivAt

theorem identity_profile_fails_at_origin [Nontrivial E] :
    ¬ DifferentiableAt ℝ (fun r : E => ‖r‖) 0 :=
  not_differentiableAt_norm_zero E

end SignalY.PhysicsRadialPotential

#print axioms SignalY.PhysicsRadialPotential.norm_derivative_away_from_origin
#print axioms SignalY.PhysicsRadialPotential.radial_derivative
#print axioms SignalY.PhysicsRadialPotential.radial_gradient_parallel
#print axioms SignalY.PhysicsRadialPotential.radial_torque_zero
#print axioms SignalY.PhysicsRadialPotential.radial_differentiable_at_origin_implies_zero
#print axioms SignalY.PhysicsRadialPotential.squared_radius_is_smooth_at_origin
#print axioms SignalY.PhysicsRadialPotential.identity_profile_fails_at_origin
