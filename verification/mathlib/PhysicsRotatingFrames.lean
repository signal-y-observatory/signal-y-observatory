import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Normed.Operator.LinearIsometry

/-! PDF §8.2 (PDF pp. 339–340, printed pp. 263–264).
A shared origin cancels. A moving linear frame adds a product-rule term. -/
namespace SignalY.PhysicsRotatingFrames

theorem common_origin {G : Type*} [AddCommGroup G] (A B c : G) :
    (B - c) - (A - c) = B - A := by abel

variable {E F : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem common_origin_velocity {A B c : ℝ → E} {s : Set ℝ} {t : ℝ} {vA vB vc : E}
    (hA : HasDerivWithinAt A vA s t) (hB : HasDerivWithinAt B vB s t)
    (hc : HasDerivWithinAt c vc s t) :
    HasDerivWithinAt (fun u => (B u - c u) - (A u - c u)) (vB - vA) s t := by
  have deriv : HasDerivWithinAt (fun u => (B u - c u) - (A u - c u))
      ((vB - vc) - (vA - vc)) s t := (hB.sub hc).sub (hA.sub hc)
  simpa only [common_origin] using deriv

theorem transported_difference (Q : E →L[ℝ] F) (A B c : E) :
    Q (B - c) - Q (A - c) = Q (B - A) := by
  rw [← map_sub, common_origin]

theorem rotating_velocity {A B c : ℝ → E} {Q : ℝ → E →L[ℝ] F}
    {s : Set ℝ} {t : ℝ} {vA vB : E} {Qdot : E →L[ℝ] F}
    (hA : HasDerivWithinAt A vA s t) (hB : HasDerivWithinAt B vB s t)
    (hQ : HasDerivWithinAt Q Qdot s t) :
    HasDerivWithinAt
      (fun u => Q u (B u - c u) - Q u (A u - c u))
      (Qdot (B t - A t) + Q t (vB - vA)) s t := by
  have deriv : HasDerivWithinAt (fun u => Q u (B u - A u))
      (Qdot (B t - A t) + Q t (vB - vA)) s t := hQ.clm_apply (hB.sub hA)
  simpa only [transported_difference] using deriv

theorem isometric_frame_retains_length_and_recovers
    (Q : E ≃ₗᵢ[ℝ] F) (r : E) : ‖Q r‖ = ‖r‖ ∧ Q.symm (Q r) = r :=
  ⟨Q.norm_map r, Q.symm_apply_apply r⟩

noncomputable def planarTurn (t : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (Real.cos t * x.1 - Real.sin t * x.2, Real.sin t * x.1 + Real.cos t * x.2)

theorem planarTurn_retains_squared_length (t : ℝ) (x : ℝ × ℝ) :
    (planarTurn t x).1 ^ 2 + (planarTurn t x).2 ^ 2 = x.1 ^ 2 + x.2 ^ 2 := by
  calc
    _ = (Real.sin t ^ 2 + Real.cos t ^ 2) * (x.1 ^ 2 + x.2 ^ 2) := by
      unfold planarTurn
      dsimp
      ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq, one_mul]

/-- A fixed source vector (1,0) acquires nonzero coordinate velocity in a rotating
frame without any change in its squared Euclidean length. -/
theorem fixed_vector_has_moving_rotated_coordinates :
    HasDerivAt (fun t => planarTurn t (1, 0)) (0, 1) 0 := by
  simpa [planarTurn] using (Real.hasDerivAt_cos (0 : ℝ)).prodMk (Real.hasDerivAt_sin (0 : ℝ))

end SignalY.PhysicsRotatingFrames

#print axioms SignalY.PhysicsRotatingFrames.common_origin
#print axioms SignalY.PhysicsRotatingFrames.common_origin_velocity
#print axioms SignalY.PhysicsRotatingFrames.transported_difference
#print axioms SignalY.PhysicsRotatingFrames.rotating_velocity
#print axioms SignalY.PhysicsRotatingFrames.isometric_frame_retains_length_and_recovers
#print axioms SignalY.PhysicsRotatingFrames.planarTurn_retains_squared_length
#print axioms SignalY.PhysicsRotatingFrames.fixed_vector_has_moving_rotated_coordinates
