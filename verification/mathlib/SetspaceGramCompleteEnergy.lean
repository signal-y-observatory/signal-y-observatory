import SetspaceGramCompleteZero
namespace SignalY.SetspaceGramCompleteEnergy
open SignalY.SetspacePrimitiveCard SignalY.SetspacePrimitiveEnergy
open SignalY.SetspacePrimitiveVector SignalY.SetspaceGramDomain
open SignalY.SetspaceGramSpectral SignalY.SetspaceGramModeIntegral
open SignalY.SetspaceGramActive SignalY.SetspaceGramActiveBinding
open SignalY.SetspaceGramEnergyInvariant SignalY.SetspaceGramCompleteZero
theorem inactive_pointwise (n : ℕ) (j : Primitive n) (x : ℝ × ℝ)
    (hx : x ∈ domain) (hj : j ∉ active n) : mode n j x = 0 :=
  complete_zero n j x (inactive_zero n j hj) hx
theorem active_energy_pointwise (n : ℕ) (x : ℝ × ℝ) (hx : x ∈ domain) :
    (∑ j : Primitive n, (mode n j x)^2) =
      ∑ j ∈ active n, (mode n j x)^2 := by
  classical
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro j _ hj
  rw [inactive_pointwise n j x hx hj]
  norm_num
theorem primitive_active_energy_pointwise (n : ℕ) (x : ℝ × ℝ)
    (hx : x ∈ domain) :
    energySq n x.1 x.2 = ∑ j ∈ active n, (mode n j x)^2 := by
  rw [← active_energy_pointwise n x hx]
  simp_rw [mode_forward]
  exact (energy_invariant n (primitive n x.1 x.2)).symm
#print axioms inactive_pointwise
#print axioms active_energy_pointwise
#print axioms primitive_active_energy_pointwise
end SignalY.SetspaceGramCompleteEnergy
