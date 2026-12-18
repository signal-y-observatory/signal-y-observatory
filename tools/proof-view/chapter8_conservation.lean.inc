namespace SignalY.ProofView.Chapter8Conservation

open SignalY.PhysicsFieldConservation

def constantStress : Jet := flatMetric.scale 0
def varyingStress : Jet := flatMetric.scaleBy 0 timeGradient

theorem same_values : constantStress.val = varyingStress.val := rfl

theorem distinguish_derivatives :
    constantStress.derivValue 0 0 0 = 0 ∧ varyingStress.derivValue 0 0 0 = 1 := by
  norm_num [constantStress, varyingStress, Jet.scale, Jet.scaleBy, flatMetric, eta, timeGradient]

theorem both_field_jets :
    (einstein Jet.zero flatMetric 0 0).add (flatMetric.scale 0) = constantStress.scale 1 ∧
    (einstein Jet.zero flatMetric 0 0).add (flatMetric.scaleBy 0 timeGradient) = varyingStress.scale 1 := by
  refine ⟨?_, flat_variable_lambda_field⟩
  rw [zero_einstein_on_flat]
  ext <;> simp [constantStress, Jet.zero, Jet.add, Jet.scale]

theorem constant_all_zero : ∀ j, divergence eta 0 constantStress j = 0 := by
  apply constant_lambda_conservation eta 0 Jet.zero flatMetric constantStress 0 0 0 1 (by norm_num)
  · intro j
    rw [zero_einstein_on_flat]
    simp [divergence, cov, Jet.zero]
  · exact flat_metric_compatible
  · exact both_field_jets.1

theorem varying_is_gradient : ∀ j, divergence eta 0 varyingStress j = timeGradient j := by
  intro j
  have h := variable_lambda_residue eta 0 Jet.zero flatMetric varyingStress 0 0 0 1 timeGradient
    (by intro i; rw [zero_einstein_on_flat]; simp [divergence, cov, Jet.zero])
    flat_metric_compatible both_field_jets.2 j
  rw [one_mul] at h
  rw [h]
  apply gradient_contraction
  intro r i
  fin_cases r <;> fin_cases i <;> norm_num [flatMetric, eta, Fin.sum_univ_succ]

end SignalY.ProofView.Chapter8Conservation

#print axioms SignalY.ProofView.Chapter8Conservation.same_values
#print axioms SignalY.ProofView.Chapter8Conservation.distinguish_derivatives
#print axioms SignalY.ProofView.Chapter8Conservation.both_field_jets
#print axioms SignalY.ProofView.Chapter8Conservation.constant_all_zero
#print axioms SignalY.ProofView.Chapter8Conservation.varying_is_gradient
#eval "SY_CH8_CONSERVATION_LIVE_OK"
