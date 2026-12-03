import SetspaceGramZeroMode
namespace SignalY.SetspaceGramActive
open MeasureTheory
open SignalY.SetspacePrimitiveCard SignalY.SetspaceGramSpectral
open SignalY.SetspaceGramDomain SignalY.SetspaceGramModeIntegral
open SignalY.SetspaceGramZeroMode SignalY.SetspaceGramEigenvalues
noncomputable def active (n : ℕ) : Finset (Primitive n) := by
  classical
  exact Finset.univ.filter (fun j => 0 < eigenvalues n j)
theorem mem_active (n : ℕ) (j : Primitive n) :
    j ∈ active n ↔ 0 < eigenvalues n j := by
  classical
  simp [active]
theorem inactive_zero (n : ℕ) (j : Primitive n) (h : j ∉ active n) :
    eigenvalues n j = 0 := by
  have hn := eigenvalue_nonneg n j
  have hp : ¬ 0 < eigenvalues n j := fun hp => h ((mem_active n j).2 hp)
  exact le_antisymm (le_of_not_gt hp) hn
theorem inactive_modes_ae (n : ℕ) :
    ∀ᵐ x ∂squareMeasure, ∀ j : Primitive n, j ∉ active n → mode n j x = 0 := by
  classical
  rw [ae_all_iff]
  intro j
  by_cases hj : j ∈ active n
  · exact Filter.Eventually.of_forall (fun _ h => (h hj).elim)
  · filter_upwards [(zero_mode_ae n j).1 (inactive_zero n j hj)] with x hx
    exact fun _ => hx
theorem active_energy_ae (n : ℕ) :
    ∀ᵐ x ∂squareMeasure,
      (∑ j : Primitive n, (mode n j x)^2) = ∑ j ∈ active n, (mode n j x)^2 := by
  classical
  filter_upwards [inactive_modes_ae n] with x hx
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro j _ hj
  simp [hx j hj]
#print axioms mem_active
#print axioms inactive_zero
#print axioms inactive_modes_ae
#print axioms active_energy_ae
end SignalY.SetspaceGramActive
