import PhysicsLoopTransport

/-! Signal Y R130 §8.11: a family of unit-speed great circles with an
evolving variation vector. The connection is the tangent projection
of the ambient derivative on the unit sphere. -/
namespace SignalY.PhysicsSphereGeodesics

open PhysicsLoopTransport (Vec dot xyArc)
open Real

noncomputable def path (s t : ℝ) : Vec :=
  (cos t, sin t * cos s, sin t * sin s)

noncomputable def velocity (s t : ℝ) : Vec :=
  (-sin t, cos t * cos s, cos t * sin s)

noncomputable def separation (s t : ℝ) : Vec :=
  (0, sin t * -sin s, sin t * cos s)

noncomputable def separationRate (s t : ℝ) : Vec :=
  (0, cos t * -sin s, cos t * cos s)

def project (p a : Vec) : Vec := a - dot p a • p

theorem reference_arc (t : ℝ) : path 0 t = xyArc t := by
  simp [path, xyArc]

theorem path_velocity (s t : ℝ) : HasDerivAt (path s) (velocity s t) t :=
  (hasDerivAt_cos t).prodMk
    (((hasDerivAt_sin t).mul_const (cos s)).prodMk
      ((hasDerivAt_sin t).mul_const (sin s)))

theorem path_acceleration (s t : ℝ) : HasDerivAt (velocity s) (-path s t) t := by
  have h : -path s t = (-cos t, -sin t * cos s, -sin t * sin s) := by
    change (-cos t, -(sin t * cos s), -(sin t * sin s)) = _
    simp only [neg_mul]
  rw [h]
  exact (hasDerivAt_sin t).neg.prodMk
    (((hasDerivAt_cos t).mul_const (cos s)).prodMk
      ((hasDerivAt_cos t).mul_const (sin s)))

theorem path_unit (s t : ℝ) : dot (path s t) (path s t) = 1 := by
  unfold dot path
  calc
    _ = cos t ^ 2 + sin t ^ 2 * (sin s ^ 2 + cos s ^ 2) := by ring
    _ = 1 := by rw [sin_sq_add_cos_sq]; simp

theorem speed_unit (s t : ℝ) : dot (velocity s t) (velocity s t) = 1 := by
  unfold dot velocity
  calc
    _ = sin t ^ 2 + cos t ^ 2 * (sin s ^ 2 + cos s ^ 2) := by ring
    _ = 1 := by rw [sin_sq_add_cos_sq, mul_one, sin_sq_add_cos_sq]

theorem acceleration_normal (s t : ℝ) :
    project (path s t) (-path s t) = 0 := by
  have h : dot (path s t) (-path s t) = -1 := by
    calc
      _ = -dot (path s t) (path s t) := by unfold dot; simp; ring
      _ = -1 := by rw [path_unit]
  simp [project, h]

theorem angle_derivative (s t : ℝ) :
    HasDerivAt (fun a => path a t) (separation s t) s :=
  (hasDerivAt_const s (cos t)).prodMk
    (((hasDerivAt_cos s).const_mul (sin t)).prodMk
      ((hasDerivAt_sin s).const_mul (sin t)))

theorem separation_derivative (s t : ℝ) :
    HasDerivAt (separation s) (separationRate s t) t :=
  (hasDerivAt_const t (0 : ℝ)).prodMk
    (((hasDerivAt_sin t).mul_const (-sin s)).prodMk
      ((hasDerivAt_sin t).mul_const (cos s)))

theorem separation_second_derivative (s t : ℝ) :
    HasDerivAt (separationRate s) (-separation s t) t := by
  have h : -separation s t = (0, -sin t * -sin s, -sin t * cos s) := by
    change (-(0 : ℝ), -(sin t * -sin s), -(sin t * cos s)) = _
    simp only [neg_zero, neg_mul]
  rw [h]
  exact (hasDerivAt_const t (0 : ℝ)).prodMk
    (((hasDerivAt_cos t).mul_const (-sin s)).prodMk
      ((hasDerivAt_cos t).mul_const (cos s)))

/-- Both separation derivatives are already tangent, so the covariant
second derivative is the negative of the variation vector. -/
theorem projected_separation_derivatives (s t : ℝ) :
    project (path s t) (separationRate s t) = separationRate s t ∧
      project (path s t) (-separation s t) = -separation s t := by
  have h₁ : dot (path s t) (separationRate s t) = 0 := by
    unfold dot path separationRate
    ring
  have h₂ : dot (path s t) (-separation s t) = 0 := by
    unfold dot path separation
    simp
    ring
  simp [project, h₁, h₂]

theorem separation_changes_from_rest :
    separationRate 0 (Real.pi / 2) = 0 ∧
    separation 0 (Real.pi / 2) = (0,0,1) ∧
    separation 0 0 = 0 := by
  simp [separationRate, separation]

theorem same_origin_different_endpoints :
    path 0 0 = path (Real.pi / 2) 0 ∧
      path 0 (Real.pi / 2) = (0,1,0) ∧
      path (Real.pi / 2) (Real.pi / 2) = (0,0,1) := by
  simp [path]

end SignalY.PhysicsSphereGeodesics

#print axioms SignalY.PhysicsSphereGeodesics.reference_arc
#print axioms SignalY.PhysicsSphereGeodesics.path_velocity
#print axioms SignalY.PhysicsSphereGeodesics.path_acceleration
#print axioms SignalY.PhysicsSphereGeodesics.path_unit
#print axioms SignalY.PhysicsSphereGeodesics.speed_unit
#print axioms SignalY.PhysicsSphereGeodesics.acceleration_normal
#print axioms SignalY.PhysicsSphereGeodesics.angle_derivative
#print axioms SignalY.PhysicsSphereGeodesics.separation_derivative
#print axioms SignalY.PhysicsSphereGeodesics.separation_second_derivative
#print axioms SignalY.PhysicsSphereGeodesics.projected_separation_derivatives
#print axioms SignalY.PhysicsSphereGeodesics.separation_changes_from_rest
#print axioms SignalY.PhysicsSphereGeodesics.same_origin_different_endpoints
