namespace SignalY.ProofView.Chapter8Expansion

open SignalY.PhysicsComovingExpansion

theorem slice_vectors :
    physicalDisplacement 1 (0 : ℝ) 1 = 1 ∧
    physicalDisplacement 2 (0 : ℝ) 1 = 2 := by
  norm_num [physicalDisplacement, smul_eq_mul]

theorem slice_lengths :
    distance 1 (0 : ℝ) 1 = 1 ∧ distance 2 (0 : ℝ) 1 = 2 := by
  norm_num [distance, slice_vectors.1, slice_vectors.2, Real.norm_eq_abs]

theorem inverse_at_both_scales :
    (1 : ℝ)⁻¹ • physicalDisplacement 1 (0 : ℝ) 1 = (1 : ℝ) - 0 ∧
    (2 : ℝ)⁻¹ • physicalDisplacement 2 (0 : ℝ) 1 = (1 : ℝ) - 0 :=
  ⟨recover_comoving_displacement (by norm_num) 0 1,
   recover_comoving_displacement (by norm_num) 0 1⟩

theorem same_length_opposite_direction :
    distance 2 (0 : ℝ) 1 = distance 2 (0 : ℝ) (-1) ∧
    (1 : ℝ) - 0 ≠ -1 - 0 := by
  rw [slice_lengths.2]
  norm_num [distance, physicalDisplacement, smul_eq_mul, Real.norm_eq_abs]

theorem same_readout_without_scale :
    physicalDisplacement 2 (0 : ℝ) 1 = physicalDisplacement 1 (0 : ℝ) 2 ∧
    (1 : ℝ) - 0 ≠ 2 - 0 := by
  norm_num [physicalDisplacement, smul_eq_mul]

theorem zero_scale_loses_displacement (A B : ℝ) :
    physicalDisplacement 0 A B = 0 := by
  simp [physicalDisplacement]

end SignalY.ProofView.Chapter8Expansion

#print axioms SignalY.ProofView.Chapter8Expansion.slice_vectors
#print axioms SignalY.ProofView.Chapter8Expansion.slice_lengths
#print axioms SignalY.ProofView.Chapter8Expansion.inverse_at_both_scales
#print axioms SignalY.ProofView.Chapter8Expansion.same_length_opposite_direction
#print axioms SignalY.ProofView.Chapter8Expansion.same_readout_without_scale
#print axioms SignalY.ProofView.Chapter8Expansion.zero_scale_loses_displacement
#eval "SY_CH8_EXPANSION_LIVE_OK"
