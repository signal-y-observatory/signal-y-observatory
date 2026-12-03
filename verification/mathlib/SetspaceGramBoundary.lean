import SetspaceGramRegularZero
namespace SignalY.SetspaceGramBoundary
open SignalY.SetspacePrimitiveCard SignalY.SetspaceGramDomain
open SignalY.SetspaceGramSpectral SignalY.SetspaceGramModeIntegral
open SignalY.SetspaceGramRegularZero SignalY.SetspaceGramPointwise
def regularCarrier : Set (ℝ × ℝ) :=
  interior domain ∩ {x | (x.1 + x.2 * Complex.I : ℂ) ∈ Complex.slitPlane}
theorem boundary_zero (n : ℕ) (j : Primitive n) (x : ℝ × ℝ)
    (hz : eigenvalues n j = 0) (hx : x ∈ closure regularCarrier)
    (hc : ContinuousAt (mode n j) x) :
    mode n j x = 0 :=
  pointwise_of_dense_zero (mode n j) x regularCarrier hx hc
    (fun y hy => regular_zero n j y hz hy.1 hy.2)
theorem boundary_zero_within (n : ℕ) (j : Primitive n) (x : ℝ × ℝ)
    (hz : eigenvalues n j = 0) (hx : x ∈ closure regularCarrier)
    (hc : ContinuousWithinAt (mode n j) regularCarrier x) :
    mode n j x = 0 := by
  haveI : Filter.NeBot (nhdsWithin x regularCarrier) :=
    mem_closure_iff_nhdsWithin_neBot.mp hx
  have he : mode n j =ᶠ[nhdsWithin x regularCarrier] (fun _ => (0 : ℝ)) := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact regular_zero n j y hz hy.1 hy.2
  have ht : Filter.Tendsto (mode n j) (nhdsWithin x regularCarrier) (nhds (0 : ℝ)) :=
    tendsto_const_nhds.congr' he.symm
  exact tendsto_nhds_unique hc ht
#print axioms boundary_zero
#print axioms boundary_zero_within
end SignalY.SetspaceGramBoundary
