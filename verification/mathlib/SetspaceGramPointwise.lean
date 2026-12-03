import SetspaceGramActiveBinding
namespace SignalY.SetspaceGramPointwise
open MeasureTheory
open SignalY.SetspacePrimitiveCard SignalY.SetspaceGramDomain
open SignalY.SetspaceGramModeIntegral SignalY.SetspaceGramActive
-- Separate the local regularity obligation from the zero-mode theorem.
theorem pointwise_of_dense_zero (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ)
    (s : Set (ℝ × ℝ)) (hx : x ∈ closure s)
    (hc : ContinuousAt f x) (hz : ∀ y ∈ s, f y = 0) :
    f x = 0 := by
  have ht : Filter.Tendsto f (nhdsWithin x s) (nhds (f x)) := hc.continuousWithinAt
  haveI : Filter.NeBot (nhdsWithin x s) := mem_closure_iff_nhdsWithin_neBot.mp hx
  have he : f =ᶠ[nhdsWithin x s] (fun _ => (0 : ℝ)) := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact hz y hy
  have ht0 : Filter.Tendsto f (nhdsWithin x s) (nhds (0 : ℝ)) :=
    tendsto_const_nhds.congr' he.symm
  exact tendsto_nhds_unique ht ht0
#print axioms pointwise_of_dense_zero
end SignalY.SetspaceGramPointwise
