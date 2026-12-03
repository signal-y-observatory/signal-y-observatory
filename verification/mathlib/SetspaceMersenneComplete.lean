import SetspaceMersenneTrace
namespace SignalY.SetspaceMersenneComplete
open SignalY.SetspaceMasterTrace SignalY.SetspaceMultiplicityTrace SignalY.SetspaceMersenneTrace
theorem correction_support (s : ℂ) :
    Function.support (correction s) ⊆ Set.range boundaryIndex := by
  classical
  intro n hn
  apply (boundary_range n).mp
  by_contra h
  exact hn (by simp [correction,h])
theorem mersenne_reindex (s : ℂ) :
    (∑' n : ℕ, correction s n) =
      ∑' d : ℕ, power (2^(d+1)-1) (-s) := by
  calc
    _ = ∑' d : ℕ, correction s (boundaryIndex d) :=
      (boundaryIndex_injective.tsum_eq (correction_support s)).symm
    _ = _ := tsum_congr (mersenne_term s)
theorem complete_multiplicity (s : ℂ) (hs : 1 < s.re) :
    (∑' n : ℕ, (multiplicity (n+1) : ℂ) * power (n+1) (-s)) =
      riemannZeta s + ∑' d : ℕ, power (2^(d+1)-1) (-s) := by
  rw [multiplicity_trace s hs, mersenne_reindex s]
#print axioms correction_support
#print axioms mersenne_reindex
#print axioms complete_multiplicity
end SignalY.SetspaceMersenneComplete
