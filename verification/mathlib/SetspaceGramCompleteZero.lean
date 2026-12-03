import SetspaceGramAxisClosure
namespace SignalY.SetspaceGramCompleteZero
open SignalY.SetspacePrimitiveCard SignalY.SetspaceGramDomain
open SignalY.SetspaceGramSpectral SignalY.SetspaceGramModeIntegral
open SignalY.SetspaceGramOrigin SignalY.SetspaceGramRadialBoundary
open SignalY.SetspaceGramAxisClosure
theorem complete_zero (n : ℕ) (j : Primitive n) (x : ℝ × ℝ)
    (hz : eigenvalues n j = 0) (hx : x ∈ domain) :
    mode n j x = 0 := by
  by_cases ha : (x.1 + x.2 * Complex.I : ℂ) ∈ Complex.slitPlane
  · exact regular_boundary_zero n j x hz hx ha
  · rcases x with ⟨u,v⟩
    change ¬ (0 < ((u : ℂ) + (v : ℂ)*Complex.I).re ∨
      ((u : ℂ) + (v : ℂ)*Complex.I).im ≠ 0) at ha
    simp at ha
    have hu : u ≤ 0 := ha.1
    have hv : v = 0 := ha.2
    subst v
    rcases lt_or_eq_of_le hu with hneg | heq
    · exact axis_zero n j hz u hx.1.1 hneg
    · subst u
      exact origin_zero n j hz
#print axioms complete_zero
end SignalY.SetspaceGramCompleteZero
