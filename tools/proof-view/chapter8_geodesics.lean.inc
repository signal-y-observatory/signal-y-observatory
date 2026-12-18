namespace SignalY.ProofView.Chapter8Geodesics

open SignalY.PhysicsSphereGeodesics
open SignalY.PhysicsLoopTransport (Vec dot xyArc)

theorem keep_reference_arc (t : ℝ) : path 0 t = xyArc t :=
  reference_arc t

theorem both_paths_geodesic (t : ℝ) :
    ∀ s ∈ ({0, Real.pi / 2} : Set ℝ),
      HasDerivAt (path s) (velocity s t) t ∧ HasDerivAt (velocity s) (-path s t) t ∧
      project (path s t) (-path s t) = 0 ∧ dot (velocity s t) (velocity s t) = 1 := by
  intro s _
  exact ⟨path_velocity s t, path_acceleration s t, acceleration_normal s t, speed_unit s t⟩

theorem start_positions :
    path 0 0 = (1,0,0) ∧ path (Real.pi / 2) 0 = (1,0,0) := by
  simp [path]

theorem quarter_positions :
    path 0 (Real.pi / 2) = (0,1,0) ∧ path (Real.pi / 2) (Real.pi / 2) = (0,0,1) :=
  same_origin_different_endpoints.2

theorem finite_displacement_changes :
    path (Real.pi / 2) 0 - path 0 0 = 0 ∧
    path (Real.pi / 2) (Real.pi / 2) - path 0 (Real.pi / 2) = (0,-1,1) := by
  rw [start_positions.1, start_positions.2, quarter_positions.1, quarter_positions.2]
  norm_num

end SignalY.ProofView.Chapter8Geodesics

#print axioms SignalY.ProofView.Chapter8Geodesics.keep_reference_arc
#print axioms SignalY.ProofView.Chapter8Geodesics.both_paths_geodesic
#print axioms SignalY.ProofView.Chapter8Geodesics.start_positions
#print axioms SignalY.ProofView.Chapter8Geodesics.quarter_positions
#print axioms SignalY.ProofView.Chapter8Geodesics.finite_displacement_changes
#eval "SY_CH8_GEODESICS_LIVE_OK"
