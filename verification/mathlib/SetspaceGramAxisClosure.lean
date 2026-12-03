import SetspaceGramNegativeAxis
namespace SignalY.SetspaceGramAxisClosure
open SignalY.SetspacePrimitiveCard SignalY.SetspaceGramDomain
open SignalY.SetspaceFieldGeometry SignalY.SetspaceGramSpectral
open SignalY.SetspaceGramModeIntegral SignalY.SetspaceGramBoundary
open SignalY.SetspaceGramLiftClosure SignalY.SetspaceGramNegativeAxis
noncomputable def liftedPath (u t : ℝ) : ℝ × ℝ × ℝ := liftPoint (path u t)
theorem lifted_path_continuous (u : ℝ) (hu : u < 0) :
    ContinuousWithinAt (liftedPath u) (Set.Ioo 0 1) 1 := by
  have h₁ : Continuous (fun t : ℝ => t*u) := by fun_prop
  have h₂ : Continuous (fun t : ℝ => 1-t) := by fun_prop
  exact h₁.continuousAt.continuousWithinAt.prodMk
    (h₂.continuousAt.continuousWithinAt.prodMk (path_angle u hu))
theorem axis_closure (u : ℝ) (hu : -1 ≤ u) (hn : u < 0) :
    liftPoint (u,0) ∈ closure liftedCarrier := by
  have h1 : (1 : ℝ) ∈ closure (Set.Ioo 0 1) := by
    rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    exact ⟨by norm_num, le_rfl⟩
  haveI : Filter.NeBot (nhdsWithin (1 : ℝ) (Set.Ioo 0 1)) :=
    mem_closure_iff_nhdsWithin_neBot.mp h1
  have he : ∀ᶠ t in nhdsWithin (1 : ℝ) (Set.Ioo 0 1),
      liftedPath u t ∈ closure liftedCarrier := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact subset_closure ⟨path u t, path_regular u hu hn t ht, rfl⟩
  have h := isClosed_closure.mem_of_tendsto (lifted_path_continuous u hn) he
  simpa [liftedPath, path] using h
theorem axis_zero (n : ℕ) (j : Primitive n) (hz : eigenvalues n j = 0)
    (u : ℝ) (hu : -1 ≤ u) (hn : u < 0) :
    mode n j (u,0) = 0 :=
  original_zero n j hz (u,0) (axis_closure u hu hn)
#print axioms lifted_path_continuous
#print axioms axis_closure
#print axioms axis_zero
end SignalY.SetspaceGramAxisClosure
