namespace SignalY.ProofView.Chapter8Deviation

open SignalY.PhysicsSphereGeodesics
open SignalY.PhysicsSphereDeviation

theorem pinned_equator :
    path 0 (Real.pi / 2) = (0,1,0) ∧ separation 0 (Real.pi / 2) = (0,0,1) :=
  ⟨same_origin_different_endpoints.2.1, separation_changes_from_rest.2.1⟩

theorem regular_directions (a b : ℝ)
    (h : a • velocity 0 (Real.pi / 2) + b • separation 0 (Real.pi / 2) = 0) :
    a = 0 ∧ b = 0 :=
  chart_directions_independent 0 (Real.pi / 2) (by simp) a b h

theorem zero_rate_but_second_changes :
    covariant timeAxis separation 0 (Real.pi / 2) = 0 ∧
      covariant timeAxis (covariant timeAxis separation) 0 (Real.pi / 2) = (0,0,-1) := by
  constructor
  · exact equator_initial_parallel_nonzero_curvature.1
  · rw [covariant_time, covariant_time, time_of_separation, alongTime,
      (separation_second_derivative 0 (Real.pi / 2)).deriv]
    rw [(projected_separation_derivatives 0 (Real.pi / 2)).2, pinned_equator.2]
    norm_num

theorem curvature_three_terms :
    covariant timeAxis (covariant angleAxis velocity) 0 (Real.pi / 2) = (0,0,-1) ∧
    covariant angleAxis (covariant timeAxis velocity) 0 (Real.pi / 2) = 0 ∧
    covariant (bracket timeAxis angleAxis) velocity 0 (Real.pi / 2) = 0 := by
  constructor
  · rw [covariant_angle, covariant_time, time_after_angle_velocity, pinned_equator.2]
    norm_num
  · constructor
    · rw [covariant_time, covariant_angle, angle_after_time_velocity]
    · rw [bracket_term_vanishes]

theorem same_value_by_both_routes :
    covariant timeAxis (covariant timeAxis separation) 0 (Real.pi / 2) =
      sphereCurvature timeAxis angleAxis velocity 0 (Real.pi / 2) ∧
    sphereCurvature timeAxis angleAxis velocity 0 (Real.pi / 2) = (0,0,-1) :=
  ⟨jacobi_along_meridians 0 (Real.pi / 2), equator_initial_parallel_nonzero_curvature.2⟩

end SignalY.ProofView.Chapter8Deviation

#print axioms SignalY.ProofView.Chapter8Deviation.pinned_equator
#print axioms SignalY.ProofView.Chapter8Deviation.regular_directions
#print axioms SignalY.ProofView.Chapter8Deviation.zero_rate_but_second_changes
#print axioms SignalY.ProofView.Chapter8Deviation.curvature_three_terms
#print axioms SignalY.ProofView.Chapter8Deviation.same_value_by_both_routes
#eval "SY_CH8_DEVIATION_LIVE_OK"
