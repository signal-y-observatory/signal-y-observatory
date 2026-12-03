import SetspaceGramRegular
import Mathlib.MeasureTheory.Measure.OpenPos
namespace SignalY.SetspaceGramRegularZero
open MeasureTheory
open SignalY.SetspacePrimitiveCard SignalY.SetspaceGramDomain
open SignalY.SetspaceGramSpectral SignalY.SetspaceGramModeIntegral
open SignalY.SetspaceGramZeroMode SignalY.SetspaceGramRegular SignalY.SetspaceGramPointwise
open SignalY.SetspaceFieldGeometry
theorem angle_regular (x : ℝ × ℝ)
    (hx : (x.1 + x.2 * Complex.I : ℂ) ∈ Complex.slitPlane) :
    ContinuousAt (fun y : ℝ × ℝ => angle y.1 y.2) x := by
  unfold angle
  have hg : ContinuousAt (fun y : ℝ × ℝ => (y.1 + y.2 * Complex.I : ℂ)) x := by
    fun_prop
  let g : ℝ × ℝ → ℂ := fun y => y.1 + y.2 * Complex.I
  have ht : ContinuousAt Complex.arg (g x) := Complex.continuousAt_arg hx
  change ContinuousAt (Complex.arg ∘ g) x
  exact Filter.Tendsto.comp ht hg
theorem zero_dense_on_domain (n : ℕ) (j : Primitive n)
    (hz : eigenvalues n j = 0) (x : ℝ × ℝ) (hx : x ∈ interior domain) :
    x ∈ closure {y : ℝ × ℝ | y ∈ domain ∧ mode n j y = 0} := by
  have ha := (zero_mode_ae n j).mp hz
  unfold squareMeasure at ha
  have hb := (ae_restrict_iff' (measurableSet_Icc.prod measurableSet_Icc)).mp ha
  have hd := MeasureTheory.Measure.dense_of_ae hb
  rw [mem_closure_iff_nhds]
  intro U hU
  have hV : U ∩ interior domain ∈ nhds x :=
    Filter.inter_mem hU (IsOpen.mem_nhds isOpen_interior hx)
  obtain ⟨y, hy, hz'⟩ := (mem_closure_iff_nhds.mp (hd x)) (U ∩ interior domain) hV
  exact ⟨y, hy.1, interior_subset hy.2, hz' (interior_subset hy.2)⟩
theorem regular_zero (n : ℕ) (j : Primitive n) (x : ℝ × ℝ)
    (hz : eigenvalues n j = 0) (hx : x ∈ interior domain)
    (ha : (x.1 + x.2 * Complex.I : ℂ) ∈ Complex.slitPlane) :
    mode n j x = 0 :=
  pointwise_of_dense_zero (mode n j) x _ (zero_dense_on_domain n j hz x hx)
    (mode_continuous_at n j x (angle_regular x ha)) (fun y hy => hy.2)
#print axioms angle_regular
#print axioms zero_dense_on_domain
#print axioms regular_zero
end SignalY.SetspaceGramRegularZero
