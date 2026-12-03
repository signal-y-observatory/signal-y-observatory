import SetspaceGramLiftClosure
namespace SignalY.SetspaceGramOrigin
open SignalY.SetspacePrimitiveCard SignalY.SetspaceGramDomain
open SignalY.SetspaceFieldGeometry SignalY.SetspaceGramSpectral
open SignalY.SetspaceGramModeIntegral SignalY.SetspaceGramBoundary
open SignalY.SetspaceGramLiftClosure
theorem positive_ray (t : ℝ) (ht : 0 < t) (h1 : t < 1) :
    liftPoint (t,0) ∈ liftedCarrier := by
  refine ⟨(t,0), ?_, rfl⟩
  constructor
  · unfold domain
    rw [interior_prod_eq, interior_Icc]
    exact ⟨⟨by linarith, h1⟩, ⟨by norm_num, by norm_num⟩⟩
  · change ((t : ℂ) + (0 : ℝ) * Complex.I) ∈ Complex.slitPlane
    simp only [Complex.ofReal_zero, zero_mul, add_zero]
    exact Or.inl (by simpa using ht)
theorem ray_angle (t : ℝ) (ht : 0 ≤ t) :
    liftPoint (t,0) = (t,0,0) := by
  unfold liftPoint angle
  simp [Complex.arg_ofReal_of_nonneg ht]
theorem origin_closure :
    liftPoint (0,0) ∈ closure liftedCarrier := by
  have hc : Continuous (fun t : ℝ => (t, (0 : ℝ), (0 : ℝ))) := by fun_prop
  have h0 : (0 : ℝ) ∈ closure (Set.Ioo 0 1) := by
    rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    exact ⟨le_rfl, by norm_num⟩
  have hm : Set.MapsTo (fun t : ℝ => (t, (0 : ℝ), (0 : ℝ))) (Set.Ioo 0 1) liftedCarrier := by
    intro t ht
    change (t, (0 : ℝ), (0 : ℝ)) ∈ liftedCarrier
    rw [← ray_angle t ht.1.le]
    exact positive_ray t ht.1 ht.2
  rw [ray_angle 0 le_rfl]
  exact (hm.closure hc) h0
theorem origin_zero (n : ℕ) (j : Primitive n) (hz : eigenvalues n j = 0) :
    mode n j (0,0) = 0 :=
  original_zero n j hz (0,0) origin_closure
#print axioms positive_ray
#print axioms ray_angle
#print axioms origin_closure
#print axioms origin_zero
end SignalY.SetspaceGramOrigin
