import PhysicsFieldConservation

/-! Compare any two admissible local field records on one held geometry.
The two values and gradients are independent inputs, not a choice between presets. -/
namespace SignalY.PhysicsFieldPairComparison

open PhysicsFieldConservation
open scoped BigOperators

theorem pair_divergence_change
    (gInv : Tensor) (Gamma : Connection) (ricci g stressA stressB : Jet)
    (R : ℝ) (dR : Ix → ℝ) (lambdaA lambdaB coupling : ℝ)
    (dA dB : Ix → ℝ) (hc : coupling ≠ 0)
    (bianchi : ∀ j, divergence gInv Gamma (einstein ricci g R dR) j = 0)
    (metric : ∀ r i j, cov Gamma g r i j = 0)
    (inverse : ∀ r j, (∑ i, gInv i r * g.val i j) = if r = j then 1 else 0)
    (fieldA : (einstein ricci g R dR).add (g.scaleBy lambdaA dA) = stressA.scale coupling)
    (fieldB : (einstein ricci g R dR).add (g.scaleBy lambdaB dB) = stressB.scale coupling)
    (j : Ix) :
    divergence gInv Gamma stressB j - divergence gInv Gamma stressA j =
      (dB j - dA j) / coupling := by
  have ha := variable_lambda_residue gInv Gamma ricci g stressA R dR lambdaA coupling dA
    bianchi metric fieldA j
  have hb := variable_lambda_residue gInv Gamma ricci g stressB R dR lambdaB coupling dB
    bianchi metric fieldB j
  rw [gradient_contraction gInv g.val dA j inverse] at ha
  rw [gradient_contraction gInv g.val dB j inverse] at hb
  apply (eq_div_iff hc).mpr
  calc
    _ = coupling * divergence gInv Gamma stressB j -
        coupling * divergence gInv Gamma stressA j := by ring
    _ = _ := by rw [ha, hb]

theorem flat_pair_any_gradients (lambdaA lambdaB : ℝ) (dA dB : Ix → ℝ) (j : Ix) :
    divergence eta 0 (flatMetric.scaleBy lambdaB dB) j -
      divergence eta 0 (flatMetric.scaleBy lambdaA dA) j = dB j - dA j := by
  have bianchi (i : Ix) : divergence eta 0 (einstein Jet.zero flatMetric 0 0) i = 0 := by
    rw [zero_einstein_on_flat]
    simp [divergence, cov, Jet.zero]
  have inv (r i : Ix) : (∑ n, eta n r * flatMetric.val n i) = if r = i then 1 else 0 := by
    fin_cases r <;> fin_cases i <;> norm_num [flatMetric, eta, Fin.sum_univ_succ]
  have field (l : ℝ) (d : Ix → ℝ) :
      (einstein Jet.zero flatMetric 0 0).add (flatMetric.scaleBy l d) =
        (flatMetric.scaleBy l d).scale 1 := by
    rw [zero_einstein_on_flat]
    ext <;> simp [Jet.zero, Jet.add, Jet.scale]
  simpa only [div_one] using pair_divergence_change eta 0 Jet.zero flatMetric
    (flatMetric.scaleBy lambdaA dA) (flatMetric.scaleBy lambdaB dB)
    0 0 lambdaA lambdaB 1 dA dB (by norm_num) bianchi flat_metric_compatible
    inv (field lambdaA dA) (field lambdaB dB) j

theorem spatial_not_time_preset :
    divergence eta 0 (flatMetric.scaleBy 7 (fun j => if j = 2 then 3 else 0)) 2 -
      divergence eta 0 (flatMetric.scaleBy (-4) (fun j => if j = 2 then 1 else 0)) 2 = 2 := by
  rw [flat_pair_any_gradients]
  norm_num

end SignalY.PhysicsFieldPairComparison

#print axioms SignalY.PhysicsFieldPairComparison.pair_divergence_change
#print axioms SignalY.PhysicsFieldPairComparison.flat_pair_any_gradients
#print axioms SignalY.PhysicsFieldPairComparison.spatial_not_time_preset
