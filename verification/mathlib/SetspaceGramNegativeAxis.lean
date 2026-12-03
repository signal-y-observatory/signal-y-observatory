import SetspaceGramRadialBoundary
namespace SignalY.SetspaceGramNegativeAxis
open SignalY.SetspacePrimitiveCard SignalY.SetspaceGramDomain
open SignalY.SetspaceFieldGeometry SignalY.SetspaceGramSpectral
open SignalY.SetspaceGramModeIntegral SignalY.SetspaceGramBoundary
open SignalY.SetspaceGramLiftClosure SignalY.SetspaceGramRadialBoundary
def path (u t : ℝ) : ℝ × ℝ := (t*u,1-t)
def complexPath (u t : ℝ) : ℂ := (t*u : ℝ) + (1-t : ℝ)*Complex.I
theorem path_regular (u : ℝ) (hu : -1 ≤ u) (hn : u < 0)
    (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    path u t ∈ regularCarrier := by
  constructor
  · unfold path domain
    rw [interior_prod_eq, interior_Icc]
    change (t*u ∈ Set.Ioo (-1 : ℝ) 1) ∧ (1-t ∈ Set.Ioo (-1 : ℝ) 1)
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · have ht1 := ht.2
      nlinarith [mul_nonneg ht.1.le (show 0 ≤ u+1 by linarith)]
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos ht.1.le hn.le]
    · linarith [ht.2]
    · linarith [ht.1]
  · change complexPath u t ∈ Complex.slitPlane
    apply Or.inr
    simp [complexPath]
    linarith [ht.2]
theorem path_angle (u : ℝ) (hu : u < 0) :
    ContinuousWithinAt (fun t : ℝ => angle (path u t).1 (path u t).2)
      (Set.Ioo 0 1) 1 := by
  have hc : Continuous (complexPath u) := by unfold complexPath; fun_prop
  have hm : Set.MapsTo (complexPath u) (Set.Ioo 0 1) {z : ℂ | 0 ≤ z.im} := by
    intro t ht
    change 0 ≤ (complexPath u t).im
    simp [complexPath]
    linarith [ht.2]
  have hr : (complexPath u 1).re < 0 := by simpa [complexPath] using hu
  have hi : (complexPath u 1).im = 0 := by simp [complexPath]
  exact (Complex.continuousWithinAt_arg_of_re_neg_of_im_zero hr hi).comp hc.continuousAt.continuousWithinAt hm
#print axioms path_regular
#print axioms path_angle
end SignalY.SetspaceGramNegativeAxis
