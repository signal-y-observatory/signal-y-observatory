import SetspaceMultiplicityTrace
import SetspaceFieldBound
import SignalY.SetspaceFibers
namespace SignalY.SetspaceFieldFiberBinding
open SignalY.SetspaceHorizon SignalY.SetspaceFibers
open SignalY.SetspaceMultiplicityTrace
noncomputable def depths (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (n+1)).filter (valid n)
theorem mem_depths (n k : ℕ) : k ∈ depths n ↔ valid n k := by
  classical
  simp only [depths, Finset.mem_filter, Finset.mem_range]
  constructor
  · exact And.right
  · intro h
    exact ⟨by have hh := horizon_ge k; have hv := h.1; omega, h⟩
theorem depths_nonempty (n : ℕ) : (depths n).Nonempty := by
  obtain ⟨k,hk⟩ := fiber_exists n
  exact ⟨k,(mem_depths n k).2 hk⟩
theorem boundary_two (n : ℕ) (h : boundary n) :
    (depths n).card = 2 := by
  classical
  obtain ⟨d,hd⟩ := h
  have he : n = horizon (d+1) := hd
  have hv := boundary_double d
  have h0 : valid n d := he ▸ hv.1
  have h1 : valid n (d+1) := he ▸ hv.2
  have heq : depths n = {d,d+1} := by
    ext k
    rw [mem_depths]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hk
      by_cases hl : k < d
      · exact False.elim (no_triple n k d (d+1) hk h0 h1 hl (by omega))
      · by_cases hr : d+1 < k
        · exact False.elim (no_triple n d (d+1) k h0 h1 hk (by omega) hr)
        · omega
    · rintro (rfl | rfl)
      · exact h0
      · exact h1
  rw [heq]
  simp
theorem nonboundary_one (n : ℕ) (h : ¬ boundary n) :
    (depths n).card = 1 := by
  classical
  obtain ⟨d,hd⟩ := fiber_exists n
  have heq : depths n = {d} := by
    ext k
    rw [mem_depths, Finset.mem_singleton]
    constructor
    · intro hk
      rcases lt_trichotomy k d with hl | he | hr
      · have hh := fiber_overlap n k d hk hd hl
        exact False.elim (h ⟨k, by rw [hh.1] at hh; exact hh.2⟩)
      · exact he
      · have hh := fiber_overlap n d k hd hk hr
        exact False.elim (h ⟨d, by rw [hh.1] at hh; exact hh.2⟩)
    · rintro rfl
      exact hd
  rw [heq]
  simp
theorem exact_card (n : ℕ) : (depths n).card = SetspaceMultiplicityTrace.multiplicity n := by
  classical
  by_cases h : boundary n
  · rw [boundary_two n h]
    simp [SetspaceMultiplicityTrace.multiplicity,h]
  · rw [nonboundary_one n h]
    simp [SetspaceMultiplicityTrace.multiplicity,h]
#print axioms mem_depths
#print axioms depths_nonempty
#print axioms boundary_two
#print axioms nonboundary_one
#print axioms exact_card
end SignalY.SetspaceFieldFiberBinding
