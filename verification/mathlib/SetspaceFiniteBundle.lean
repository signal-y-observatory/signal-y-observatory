import SetspaceComplex
import SetspaceComposite
namespace SignalY.SetspaceFiniteBundle
open SignalY.SetspaceComplex
open scoped BigOperators
noncomputable def bundle (f : List (ℝ × ℕ)) (z : ℂ) : ℂ :=
  (f.map fun x => character x.1 x.2 z).prod
theorem bundle_nonzero (f : List (ℝ × ℕ)) (z : ℂ)
    (hp : ∀ x ∈ f, 1 < x.1) (hz : z.re ≠ 0) :
    bundle f z ≠ 0 := by
  induction f with
  | nil => simp [bundle]
  | cons x xs ih =>
    have hx : 1 < x.1 := hp x (by simp)
    have ht : ∀ y ∈ xs, 1 < y.1 := fun y hy => hp y (by simp [hy])
    have hc : character x.1 x.2 z ≠ 0 := fun h => hz (character_zero x.1 hx x.2 z h)
    simpa [bundle] using mul_ne_zero hc (ih ht)
theorem bundle_zero (f : List (ℝ × ℕ)) (z : ℂ)
    (hp : ∀ x ∈ f, 1 < x.1) (h : bundle f z = 0) :
    z.re = 0 := by
  by_contra hn
  exact bundle_nonzero f z hp hn h
theorem zero_factor (f : List (ℝ × ℕ)) (z : ℂ)
    (h : bundle f z = 0) : ∃ x ∈ f, character x.1 x.2 z = 0 := by
  induction f with
  | nil => simp [bundle] at h
  | cons x xs ih =>
    change character x.1 x.2 z * bundle xs z = 0 at h
    rcases mul_eq_zero.mp h with hx | hs
    · exact ⟨x, by simp, hx⟩
    · obtain ⟨y, hy, hzero⟩ := ih hs
      exact ⟨y, by simp [hy], hzero⟩
#print axioms bundle_nonzero
#print axioms bundle_zero
#print axioms zero_factor
end SignalY.SetspaceFiniteBundle
