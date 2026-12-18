import PhysicsLorentzIntervals
import PhysicsCausalChains
import Mathlib.Analysis.Real.Sqrt

/-! PDF §8.5 (PDF p. 341, printed p. 265).
The measure is the sum of the individual inertial segment lengths. -/
namespace SignalY.PhysicsProperTime

open SignalY.PhysicsLorentzIntervals
open SignalY.PhysicsCausalChains
open Matrix

noncomputable def segmentTime (c : ℝ) (r : SignalY.PhysicsLorentzIntervals.Event) : ℝ :=
  Real.sqrt (interval r) / c

noncomputable def properTime (c : ℝ) (rs : List SignalY.PhysicsLorentzIntervals.Event) : ℝ :=
  (rs.map (segmentTime c)).sum

theorem properTime_preserved {L : Frame} (h : Lᵀ * eta * L = eta)
    (c : ℝ) (rs : List SignalY.PhysicsLorentzIntervals.Event) :
    properTime c (rs.map (fun r => L *ᵥ r)) = properTime c rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
      simp only [List.map_cons, properTime, List.sum_cons] at ih ⊢
      rw [ih]
      simp only [segmentTime, interval_preserved h]

abbrev Step := SignalY.PhysicsCausalChains.Event (EuclideanSpace ℝ (Fin 3))

noncomputable def coordinates (r : Step) : SignalY.PhysicsLorentzIntervals.Event :=
  ![r.1, r.2 0, r.2 1, r.2 2]

theorem interval_of_step (r : Step) :
    interval (coordinates r) = r.1 ^ 2 - ‖r.2‖ ^ 2 := by
  rw [interval_coordinates, EuclideanSpace.real_norm_sq_eq]
  simp [coordinates, Fin.sum_univ_succ]
  ring

theorem timelike_radicand_positive {r : Step} (h : FutureTimelike r) :
    0 < interval (coordinates r) := by
  rw [interval_of_step]
  exact sub_pos.mpr ((sq_lt_sq₀ (norm_nonneg r.2) ((norm_nonneg r.2).trans h.le)).mpr h)

noncomputable def half : EuclideanSpace ℝ (Fin 3) :=
  (1 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)

theorem norm_half : ‖half‖ = (1 / 2 : ℝ) := by
  norm_num [half, norm_smul]

noncomputable def still : List Step := [(1, 0), (1, 0)]
noncomputable def outAndBack : List Step := [(1, half), (1, -half)]

theorem original_step_witnesses :
    still.sum = (2, 0) ∧ outAndBack.sum = (2, 0) ∧
      (∀ r ∈ still, FutureTimelike r) ∧ (∀ r ∈ outAndBack, FutureTimelike r) := by
  refine ⟨by norm_num [still], by norm_num [outAndBack], ?_, ?_⟩
  · intro r hr
    simp only [still, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> norm_num [FutureTimelike]
  · intro r hr
    simp only [outAndBack, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> norm_num [FutureTimelike, norm_half]

theorem still_clock : properTime 1 (still.map coordinates) = 2 := by
  norm_num [still, properTime, segmentTime, interval_of_step]

theorem out_and_back_clock : properTime 1 (outAndBack.map coordinates) = Real.sqrt 3 := by
  have sqrt_four : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp [outAndBack, properTime, segmentTime, interval_of_step, norm_half]
  norm_num
  rw [sqrt_four]
  ring

theorem endpoint_cannot_recover_clock :
    still.sum = outAndBack.sum ∧
    properTime 1 (outAndBack.map coordinates) < properTime 1 (still.map coordinates) := by
  refine ⟨original_step_witnesses.1.trans original_step_witnesses.2.1.symm, ?_⟩
  rw [out_and_back_clock, still_clock]
  apply (sq_lt_sq₀ (Real.sqrt_nonneg 3) (by norm_num)).mp
  rw [Real.sq_sqrt (by norm_num)]
  norm_num

end SignalY.PhysicsProperTime

#print axioms SignalY.PhysicsProperTime.properTime_preserved
#print axioms SignalY.PhysicsProperTime.interval_of_step
#print axioms SignalY.PhysicsProperTime.timelike_radicand_positive
#print axioms SignalY.PhysicsProperTime.norm_half
#print axioms SignalY.PhysicsProperTime.original_step_witnesses
#print axioms SignalY.PhysicsProperTime.still_clock
#print axioms SignalY.PhysicsProperTime.out_and_back_clock
#print axioms SignalY.PhysicsProperTime.endpoint_cannot_recover_clock
