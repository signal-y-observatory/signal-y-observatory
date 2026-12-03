import SetspaceGramLiftContinuity
namespace SignalY.SetspaceGramLiftClosure
open SignalY.SetspacePrimitiveCard SignalY.SetspaceGramDomain
open SignalY.SetspaceFieldGeometry SignalY.SetspaceGramSpectral
open SignalY.SetspaceGramModeIntegral SignalY.SetspaceGramRegularZero
open SignalY.SetspaceGramBoundary SignalY.SetspaceGramLiftContinuity
noncomputable def liftPoint (x : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (x.1, x.2, angle x.1 x.2)
noncomputable def liftedCarrier : Set (ℝ × ℝ × ℝ) := liftPoint '' regularCarrier
theorem lifted_zero (n : ℕ) (j : Primitive n) (hz : eigenvalues n j = 0)
    (q : ℝ × ℝ × ℝ) (hq : q ∈ liftedCarrier) :
    liftedMode n j q = 0 := by
  obtain ⟨x,hx,rfl⟩ := hq
  unfold liftPoint
  rw [mode_recover]
  exact regular_zero n j x hz hx.1 hx.2
theorem closure_zero (n : ℕ) (j : Primitive n) (hz : eigenvalues n j = 0)
    (q : ℝ × ℝ × ℝ) (hq : q ∈ closure liftedCarrier) :
    liftedMode n j q = 0 := by
  have hc : IsClosed {q : ℝ × ℝ × ℝ | liftedMode n j q = 0} :=
    isClosed_eq (mode_continuous n j) continuous_const
  exact (closure_minimal (fun q hq => lifted_zero n j hz q hq) hc) hq
theorem original_zero (n : ℕ) (j : Primitive n) (hz : eigenvalues n j = 0)
    (x : ℝ × ℝ) (hx : liftPoint x ∈ closure liftedCarrier) :
    mode n j x = 0 := by
  have h := closure_zero n j hz (liftPoint x) hx
  unfold liftPoint at h
  rw [mode_recover] at h
  exact h
#print axioms lifted_zero
#print axioms closure_zero
#print axioms original_zero
end SignalY.SetspaceGramLiftClosure
