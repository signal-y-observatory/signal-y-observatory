import SetspaceGramActive
namespace SignalY.SetspaceGramActiveBinding
open MeasureTheory Matrix
open SignalY.SetspacePrimitiveCard SignalY.SetspacePrimitiveVector
open SignalY.SetspacePrimitiveEnergy SignalY.SetspaceGramSpectral
open SignalY.SetspaceGramBackward SignalY.SetspaceGramEnergyInvariant
open SignalY.SetspaceGramDomain SignalY.SetspaceGramModeIntegral
open SignalY.SetspaceGramActive
theorem mode_forward (n : ℕ) (j : Primitive n) (x : ℝ × ℝ) :
    mode n j x = forward n (primitive n x.1 x.2) j := by
  unfold mode coefficient forward
  simp only [Matrix.mulVec, dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  congr 1

theorem primitive_active_energy_ae (n : ℕ) :
    ∀ᵐ x ∂squareMeasure,
      energySq n x.1 x.2 = ∑ j ∈ active n, (mode n j x)^2 := by
  filter_upwards [active_energy_ae n] with x hx
  rw [← hx]
  simp_rw [mode_forward]
  exact (energy_invariant n (primitive n x.1 x.2)).symm
#print axioms mode_forward
#print axioms primitive_active_energy_ae
end SignalY.SetspaceGramActiveBinding
