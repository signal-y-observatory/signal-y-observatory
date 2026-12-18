import PhysicsSphereGeodesics

/-! R130 §8.11: evaluate both sides of the deviation equation on the
specific two-parameter great-circle family. All derivatives are obtained
from the same projected sphere connection. -/
namespace SignalY.PhysicsSphereDeviation

open PhysicsLoopTransport (Vec dot)
open PhysicsSphereGeodesics
open Real

abbrev Field := ℝ → ℝ → Vec
abbrev Direction := ℝ × ℝ
abbrev DirectionField := ℝ → ℝ → Direction

noncomputable def alongTime (v : Field) : Field :=
  fun s t => project (path s t) (deriv (v s) t)

noncomputable def alongAngle (v : Field) : Field :=
  fun s t => project (path s t) (deriv (fun a => v a t) s)

noncomputable def covariant (d : DirectionField) (v : Field) : Field :=
  fun s t => (d s t).1 • alongTime v s t + (d s t).2 • alongAngle v s t

def timeAxis : DirectionField := fun _ _ => (1, 0)
def angleAxis : DirectionField := fun _ _ => (0, 1)

noncomputable def diffDirection (d e : DirectionField) : DirectionField :=
  fun s t => (d s t).1 • deriv (e s) t + (d s t).2 • deriv (fun a => e a t) s

noncomputable def bracket (d e : DirectionField) : DirectionField :=
  fun s t => diffDirection d e s t - diffDirection e d s t

theorem parameter_axes_commute : bracket timeAxis angleAxis = fun _ _ => 0 := by
  funext s t
  simp [bracket, diffDirection, timeAxis, angleAxis]
  change deriv (fun _ : ℝ => ((0, 1) : Direction)) t = 0
  exact (hasDerivAt_const t ((0, 1) : Direction)).deriv

theorem covariant_time (v : Field) : covariant timeAxis v = alongTime v := by
  funext s t
  simp [covariant, timeAxis]

theorem covariant_angle (v : Field) : covariant angleAxis v = alongAngle v := by
  funext s t
  simp [covariant, angleAxis]

theorem bracket_term_vanishes (v : Field) :
    covariant (bracket timeAxis angleAxis) v = fun _ _ => 0 := by
  rw [parameter_axes_commute]
  funext s t
  simp [covariant]

theorem chart_directions_independent (s t : ℝ) (ht : sin t ≠ 0)
    (a b : ℝ) (h : a • velocity s t + b • separation s t = 0) : a = 0 ∧ b = 0 := by
  have cross : dot (velocity s t) (separation s t) = 0 := by
    unfold dot velocity separation
    ring
  have len : dot (separation s t) (separation s t) = sin t ^ 2 := by
    unfold dot separation
    calc
      _ = sin t ^ 2 * (sin s ^ 2 + cos s ^ 2) := by ring
      _ = _ := by rw [sin_sq_add_cos_sq, mul_one]
  have split (p u v : Vec) :
      dot p (a • u + b • v) = a * dot p u + b * dot p v := by
    unfold dot
    change p.1 * (a * u.1 + b * v.1) + p.2.1 * (a * u.2.1 + b * v.2.1) +
      p.2.2 * (a * u.2.2 + b * v.2.2) = _
    ring
  have az := congrArg (dot (velocity s t)) h
  rw [split, speed_unit, cross] at az
  have ha : a = 0 := by simpa [dot] using az
  have bz := congrArg (dot (separation s t)) h
  rw [split, ha, zero_mul, zero_add, len] at bz
  have hb : b * sin t ^ 2 = 0 := by simpa [dot] using bz
  exact ⟨ha, (mul_eq_zero.mp hb).resolve_right (pow_ne_zero _ ht)⟩

theorem angle_derivative_of_velocity (s t : ℝ) :
    HasDerivAt (fun a => velocity a t) (separationRate s t) s :=
  (hasDerivAt_const s (-sin t)).prodMk
    (((hasDerivAt_cos s).const_mul (cos t)).prodMk
      ((hasDerivAt_sin s).const_mul (cos t)))

theorem angle_of_velocity : alongAngle velocity = separationRate := by
  funext s t
  rw [alongAngle, (angle_derivative_of_velocity s t).deriv]
  exact (projected_separation_derivatives s t).1

theorem time_of_velocity : alongTime velocity = fun _ _ => 0 := by
  funext s t
  rw [alongTime, (path_acceleration s t).deriv]
  exact acceleration_normal s t

theorem time_after_angle_velocity (s t : ℝ) :
    alongTime (alongAngle velocity) s t = -separation s t := by
  rw [angle_of_velocity, alongTime, (separation_second_derivative s t).deriv]
  exact (projected_separation_derivatives s t).2

theorem angle_after_time_velocity (s t : ℝ) :
    alongAngle (alongTime velocity) s t = 0 := by
  rw [time_of_velocity]
  simp [alongAngle, project, dot]

noncomputable def sphereCurvature (d e : DirectionField) (v : Field) : Field :=
  fun s t => covariant d (covariant e v) s t - covariant e (covariant d v) s t -
    covariant (bracket d e) v s t

theorem curvature_on_velocity (s t : ℝ) :
    sphereCurvature timeAxis angleAxis velocity s t = -separation s t := by
  rw [sphereCurvature, bracket_term_vanishes, covariant_time, covariant_angle,
    covariant_angle, covariant_time, time_after_angle_velocity, angle_after_time_velocity]
  simp

theorem time_of_separation : alongTime separation = separationRate := by
  funext s t
  rw [alongTime, (separation_derivative s t).deriv]
  exact (projected_separation_derivatives s t).1

theorem jacobi_along_meridians (s t : ℝ) :
    covariant timeAxis (covariant timeAxis separation) s t =
      sphereCurvature timeAxis angleAxis velocity s t := by
  rw [curvature_on_velocity, covariant_time, covariant_time, time_of_separation,
    alongTime, (separation_second_derivative s t).deriv]
  exact (projected_separation_derivatives s t).2

theorem equator_initial_parallel_nonzero_curvature :
    covariant timeAxis separation 0 (Real.pi / 2) = 0 ∧
      sphereCurvature timeAxis angleAxis velocity 0 (Real.pi / 2) = (0,0,-1) := by
  rw [covariant_time, time_of_separation, curvature_on_velocity]
  simp [separationRate, separation]

end SignalY.PhysicsSphereDeviation

#print axioms SignalY.PhysicsSphereDeviation.parameter_axes_commute
#print axioms SignalY.PhysicsSphereDeviation.covariant_time
#print axioms SignalY.PhysicsSphereDeviation.covariant_angle
#print axioms SignalY.PhysicsSphereDeviation.bracket_term_vanishes
#print axioms SignalY.PhysicsSphereDeviation.chart_directions_independent
#print axioms SignalY.PhysicsSphereDeviation.angle_derivative_of_velocity
#print axioms SignalY.PhysicsSphereDeviation.angle_of_velocity
#print axioms SignalY.PhysicsSphereDeviation.time_of_velocity
#print axioms SignalY.PhysicsSphereDeviation.time_after_angle_velocity
#print axioms SignalY.PhysicsSphereDeviation.angle_after_time_velocity
#print axioms SignalY.PhysicsSphereDeviation.curvature_on_velocity
#print axioms SignalY.PhysicsSphereDeviation.time_of_separation
#print axioms SignalY.PhysicsSphereDeviation.jacobi_along_meridians
#print axioms SignalY.PhysicsSphereDeviation.equator_initial_parallel_nonzero_curvature
