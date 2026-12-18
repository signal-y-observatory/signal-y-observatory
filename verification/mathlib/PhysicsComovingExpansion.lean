import PhysicsRelationalKinematics
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! R130 §8.12: the spatially flat slice is a supplied metric. A common
comoving relation survives across scale changes, although the physical
distance generally does not. -/
namespace SignalY.PhysicsComovingExpansion

open PhysicsRelationalKinematics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def physicalDisplacement (a : ℝ) (A B : E) : E := a • B - a • A

noncomputable def distance (a : ℝ) (A B : E) : ℝ := ‖physicalDisplacement a A B‖

theorem affine_scale (a : ℝ) (A B : E) :
    physicalDisplacement a A B = a • (B - A) := by
  simp [physicalDisplacement, smul_sub]

theorem shared_origin_shift (a : ℝ) (A B d : E) :
    physicalDisplacement a (A + d) (B + d) = physicalDisplacement a A B := by
  rw [affine_scale, affine_scale, shared_translation]

theorem physical_slice_distance {a : ℝ} (ha : 0 ≤ a) (A B : E) :
    distance a A B = a * ‖B - A‖ := by
  rw [distance, affine_scale, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]

theorem slice_metric_squared {a : ℝ} (ha : 0 ≤ a) (A B : E) :
    distance a A B ^ 2 = a ^ 2 * ‖B - A‖ ^ 2 := by
  rw [physical_slice_distance ha]
  ring

theorem recover_comoving_displacement {a : ℝ} (ha : a ≠ 0) (A B : E) :
    a⁻¹ • physicalDisplacement a A B = B - A := by
  rw [affine_scale, ← mul_smul, inv_mul_cancel₀ ha, one_smul]

noncomputable def length (a : ℝ → ℝ) (r : E) (t : ℝ) : ℝ := a t * ‖r‖

omit [NormedSpace ℝ E] in
theorem length_derivative {a : ℝ → ℝ} {aDot t : ℝ} (r : E)
    (hd : HasDerivAt a aDot t) :
    HasDerivAt (length a r) (aDot * ‖r‖) t :=
  hd.mul_const ‖r‖

omit [NormedSpace ℝ E] in
theorem hubble_relation {a : ℝ → ℝ} {aDot t : ℝ} (r : E)
    (ha : 0 < a t) (hd : HasDerivAt a aDot t) :
    HasDerivAt (length a r) ((aDot / a t) * length a r t) t := by
  have h : (aDot / a t) * length a r t = aDot * ‖r‖ := by
    unfold length
    field_simp
  rw [h]
  exact length_derivative r hd

theorem expanding_distance_derivative {a : ℝ → ℝ} {aDot t : ℝ}
    (A B : E) (positive : ∀ u, 0 < a u) (hd : HasDerivAt a aDot t) :
    HasDerivAt (fun u => distance (a u) A B)
      ((aDot / a t) * distance (a t) A B) t := by
  have eq : (fun u => distance (a u) A B) = length a (B - A) := by
    funext u
    exact physical_slice_distance (positive u).le A B
  have h := hubble_relation (B - A) (positive t) hd
  rw [← eq] at h
  exact h

theorem exponential_example :
    distance (Real.exp 0) (0 : ℝ) 1 = 1 ∧
    distance (Real.exp (Real.log 2)) (0 : ℝ) 1 = 2 ∧
    (1 : ℝ) - 0 = 1 := by
  rw [physical_slice_distance (Real.exp_pos _).le,
    physical_slice_distance (Real.exp_pos _).le, Real.exp_log (by norm_num : 0 < (2 : ℝ))]
  norm_num [Real.norm_eq_abs]

theorem equal_distance_does_not_pin_displacement :
    distance 2 (0 : ℝ) 1 = distance 1 (0 : ℝ) 2 ∧
    (1 : ℝ) - 0 ≠ 2 - 0 := by
  rw [physical_slice_distance (by norm_num : (0 : ℝ) ≤ 2),
    physical_slice_distance (by norm_num : (0 : ℝ) ≤ 1)]
  norm_num [Real.norm_eq_abs]

theorem instantaneous_metric_speed_differs :
    HasDerivAt (length Real.exp (1 : ℝ)) 1 0 ∧
    HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 0 := by
  exact ⟨by simpa [Real.norm_eq_abs] using length_derivative (1 : ℝ) (Real.hasDerivAt_exp 0),
    hasDerivAt_const 0 1⟩

end SignalY.PhysicsComovingExpansion

#print axioms SignalY.PhysicsComovingExpansion.affine_scale
#print axioms SignalY.PhysicsComovingExpansion.shared_origin_shift
#print axioms SignalY.PhysicsComovingExpansion.physical_slice_distance
#print axioms SignalY.PhysicsComovingExpansion.slice_metric_squared
#print axioms SignalY.PhysicsComovingExpansion.recover_comoving_displacement
#print axioms SignalY.PhysicsComovingExpansion.length_derivative
#print axioms SignalY.PhysicsComovingExpansion.hubble_relation
#print axioms SignalY.PhysicsComovingExpansion.expanding_distance_derivative
#print axioms SignalY.PhysicsComovingExpansion.exponential_example
#print axioms SignalY.PhysicsComovingExpansion.equal_distance_does_not_pin_displacement
#print axioms SignalY.PhysicsComovingExpansion.instantaneous_metric_speed_differs
