namespace SignalY.ProofView.Chapter8Area
open SignalY.PhysicsAngularMomentum SignalY.PhysicsSweptArea
open scoped Matrix

noncomputable def r (t : ℝ) : Vec := polar 1 t
noncomputable def v (t : ℝ) : Vec := polarVelocity 1 t 0 1

theorem central_motion (t : ℝ) :
    HasDerivAt r (v t) t ∧ HasDerivAt v (-r t) t ∧
    (1 : ℝ) • (-r t) = -r t ∧ r t ⨯₃ r t = 0 := by
  refine ⟨?_, ?_, one_smul ℝ _, cross_self _⟩
  · exact (polar_velocity (hasDerivAt_const t (1 : ℝ)).hasDerivWithinAt
      (hasDerivAt_id t).hasDerivWithinAt).hasDerivAt Filter.univ_mem
  · apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · have h : HasDerivAt (fun u : ℝ => -Real.sin u) (-Real.cos t) t :=
        (Real.hasDerivAt_sin t).neg
      simpa [r, v, polar, polarVelocity] using h
    · simpa [r, v, polar, polarVelocity] using Real.hasDerivAt_cos t
    · simpa [r, v, polar, polarVelocity] using hasDerivAt_const t (0 : ℝ)

theorem gap_turns :
    r 0 = ![1, 0, 0] ∧ r (Real.pi / 2) = ![0, 1, 0] ∧ r Real.pi = ![-1, 0, 0] := by
  simp [r, polar]

theorem held_angular (t : ℝ) : angular 1 (r t) (v t) = ![0, 0, 1] := by
  funext i
  fin_cases i
  · simp [r, v, polar, polarVelocity, angular, cross_apply]
  · simp [r, v, polar, polarVelocity, angular, cross_apply]
  · change (angular 1 (r t) (v t)) 2 = 1
    simpa only [r, v, one_pow, one_mul, mul_one] using polar_angular 1 1 t 0 1

theorem rate (t : ℝ) : HasDerivAt (triangle r t) (1 / 2) t := by
  have h := area_rate_from_angular (s := Set.univ) (μ := 1) (by norm_num)
    (central_motion t).1.hasDerivWithinAt
  have hAt := h.hasDerivAt Filter.univ_mem
  rw [held_angular] at hAt
  norm_num at hAt
  exact hAt

theorem equal_arcs :
    swept r v 0 (Real.pi / 2) = Real.pi / 4 ∧
    swept r v (Real.pi / 2) Real.pi = Real.pi / 4 := by
  have h (a b : ℝ) : swept r v a b = (b - a) * (1 / 2) := by
    have exactArea := constant_angular_component_sweeps r v (μ := 1) (j := 1)
      (a := a) (b := b) (by norm_num) (fun t _ => by rw [held_angular]; rfl)
    norm_num at exactArea ⊢
    exact exactArea
  constructor <;> rw [h] <;> ring

theorem chart_sign_reversed (t : ℝ) :
    wedge (reverseOrientation (r t)) (reverseOrientation (v t)) / 2 = -(1 / 2) := by
  rw [orientation_reverses_sign]
  have h := polar_wedge 1 t 0 1
  norm_num at h
  change wedge (r t) (v t) = 1 at h
  rw [h]
  ring

end SignalY.ProofView.Chapter8Area

#print axioms SignalY.ProofView.Chapter8Area.central_motion
#print axioms SignalY.ProofView.Chapter8Area.gap_turns
#print axioms SignalY.ProofView.Chapter8Area.held_angular
#print axioms SignalY.ProofView.Chapter8Area.rate
#print axioms SignalY.ProofView.Chapter8Area.equal_arcs
#print axioms SignalY.ProofView.Chapter8Area.chart_sign_reversed
#eval "SY_CH8_AREA_LIVE_OK"
