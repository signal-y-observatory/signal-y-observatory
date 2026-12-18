namespace SignalY.ProofView.Chapter8Curvature

open PhysicsConnectionCurvature

theorem directions_at_pin :
    fieldX 1 1 = (1,0) ∧ fieldY 1 1 = (0,1) ∧ bracket fieldX fieldY 1 1 = (0,1) := by
  rw [bracket_X_Y]
  norm_num [fieldX, fieldY]

theorem compare_terms (k : ℝ) :
    covariant k fieldX (covariant k fieldY observed) 1 1 = (1, 2*k) ∧
    covariant k fieldY (covariant k fieldX observed) 1 1 = (0,0) ∧
    covariant k (bracket fieldX fieldY) observed 1 1 = (1,k) := by
  rw [(exact_direction_terms k observed).1, (exact_direction_terms k observed).2]
  rw [(exact_direction_terms k (connScaledY k observed)).1,
    (exact_direction_terms k (connX observed)).2, exact_bracket_term,
    x_after_scaled_y, scaled_y_after_x, bracket_transport]
  simp

theorem flat_at_pin :
    covariant 0 fieldX (covariant 0 fieldY observed) 1 1 -
      covariant 0 fieldY (covariant 0 fieldX observed) 1 1 = (1,0) ∧
    covariant 0 (bracket fieldX fieldY) observed 1 1 = (1,0) ∧ corrected 0 1 1 = (0,0) := by
  obtain ⟨h1, h2, h3⟩ := compare_terms 0
  rw [h1, h2, h3, curvature_value]
  norm_num

theorem curved_at_pin :
    covariant 1 fieldX (covariant 1 fieldY observed) 1 1 -
      covariant 1 fieldY (covariant 1 fieldX observed) 1 1 = (1,2) ∧
    covariant 1 (bracket fieldX fieldY) observed 1 1 = (1,1) ∧ corrected 1 1 1 = (0,1) := by
  obtain ⟨h1, h2, h3⟩ := compare_terms 1
  rw [h1, h2, h3, curvature_value]
  norm_num

theorem identical_input_at_pin : observed 1 1 = (1,0) := rfl

end SignalY.ProofView.Chapter8Curvature

#print axioms SignalY.ProofView.Chapter8Curvature.directions_at_pin
#print axioms SignalY.ProofView.Chapter8Curvature.compare_terms
#print axioms SignalY.ProofView.Chapter8Curvature.flat_at_pin
#print axioms SignalY.ProofView.Chapter8Curvature.curved_at_pin
#print axioms SignalY.ProofView.Chapter8Curvature.identical_input_at_pin
#eval "SY_CH8_CURVATURE_LIVE_OK"
