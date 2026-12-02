import SignalY.GeneratedSequence
namespace SignalY.GeneratedCoverage
open SignalY.PeriodicFilling SignalY.GeneratedSequence
 theorem diagonal_coverage (s : Subshell) : s ∈ diagonal (s.n+s.l) := by
  unfold diagonal
  apply List.mem_filterMap.mpr
  refine ⟨s.n, List.mem_range.mpr (by omega), ?_⟩
  have h : s.n+s.l-s.n = s.l := by omega
  have hv := s.valid
  simp [h,hv]
 theorem generated_coverage (s : Subshell) (k : Nat) (h : s.n+s.l ≤ k) : s ∈ generate k := by
  induction k with
  | zero => have hv := s.valid; omega
  | succ k ih =>
    rw [growth,List.mem_append]
    by_cases hk : s.n+s.l ≤ k
    · exact Or.inl (ih hk)
    · have he : s.n+s.l = k+1 := by omega
      exact Or.inr (he ▸ diagonal_coverage s)
end SignalY.GeneratedCoverage