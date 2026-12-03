import SetspaceGramOrigin
namespace SignalY.SetspaceGramRadialBoundary
open SignalY.SetspacePrimitiveCard SignalY.SetspaceGramDomain
open SignalY.SetspaceFieldGeometry SignalY.SetspaceGramSpectral
open SignalY.SetspaceGramModeIntegral SignalY.SetspaceGramBoundary
open SignalY.SetspaceGramLiftClosure SignalY.SetspaceGramRegularZero
theorem inward (x : ℝ × ℝ) (hx : x ∈ domain) (t : ℝ)
    (ht : 0 < t) (h1 : t < 1) :
    (t*x.1,t*x.2) ∈ interior domain := by
  unfold domain at hx ⊢
  rw [interior_prod_eq, interior_Icc]
  have h (a : ℝ) (ha : a ∈ Set.Icc (-1 : ℝ) 1) :
      t*a ∈ Set.Ioo (-1 : ℝ) 1 := by
    constructor <;> nlinarith [mul_nonneg ht.le (sub_nonneg.mpr ha.1), mul_nonneg ht.le (sub_nonneg.mpr ha.2)]
  exact ⟨h x.1 hx.1, h x.2 hx.2⟩
theorem radial_regular (x : ℝ × ℝ)
    (hx : (x.1 + x.2 * Complex.I : ℂ) ∈ Complex.slitPlane)
    (t : ℝ) (ht : 0 < t) :
    ((t*x.1 : ℝ) + (t*x.2 : ℝ) * Complex.I : ℂ) ∈ Complex.slitPlane := by
  change 0 < (x.1 + x.2 * Complex.I : ℂ).re ∨ (x.1 + x.2 * Complex.I : ℂ).im ≠ 0 at hx
  change 0 < ((t*x.1 : ℝ) + (t*x.2 : ℝ) * Complex.I : ℂ).re ∨
    ((t*x.1 : ℝ) + (t*x.2 : ℝ) * Complex.I : ℂ).im ≠ 0
  simp at hx ⊢
  rcases hx with h | h
  · exact Or.inl (mul_pos ht h)
  · exact Or.inr ⟨ht.ne',h⟩
theorem regular_boundary_closure (x : ℝ × ℝ) (hx : x ∈ domain)
    (ha : (x.1 + x.2 * Complex.I : ℂ) ∈ Complex.slitPlane) :
    x ∈ closure regularCarrier := by
  have hc : Continuous (fun t : ℝ => (t*x.1,t*x.2)) := by fun_prop
  have h1 : (1 : ℝ) ∈ closure (Set.Ioo 0 1) := by
    rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    exact ⟨by norm_num, le_rfl⟩
  have hm : Set.MapsTo (fun t : ℝ => (t*x.1,t*x.2)) (Set.Ioo 0 1) regularCarrier := by
    intro t ht
    exact ⟨inward x hx t ht.1 ht.2, radial_regular x ha t ht.1⟩
  have h := (hm.closure hc) h1
  simpa using h
theorem regular_boundary_zero (n : ℕ) (j : Primitive n) (x : ℝ × ℝ)
    (hz : eigenvalues n j = 0) (hx : x ∈ domain)
    (ha : (x.1 + x.2 * Complex.I : ℂ) ∈ Complex.slitPlane) :
    mode n j x = 0 :=
  boundary_zero n j x hz (regular_boundary_closure x hx ha)
    (SignalY.SetspaceGramRegular.mode_continuous_at n j x (angle_regular x ha))
#print axioms inward
#print axioms radial_regular
#print axioms regular_boundary_closure
#print axioms regular_boundary_zero
end SignalY.SetspaceGramRadialBoundary
