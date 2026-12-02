import SignalY.DiagonalOrder
namespace SignalY.GenerationBoundary
open SignalY.PeriodicFilling SignalY.GeneratedSequence SignalY.GeneratedCoverage SignalY.DiagonalOrder SignalY.SubshellOrder
 theorem generated_bound (k : Nat) (s : Subshell) (h : s ∈ generate k) : s.n+s.l ≤ k := by
  induction k with
  | zero => simp [generate] at h
  | succ k ih =>
    rw [growth,List.mem_append] at h
    rcases h with h | h
    · have hb := ih h; omega
    · have hb := diagonal_key (k+1) s h; omega
 theorem exact_coverage (k : Nat) (s : Subshell) : s ∈ generate k ↔ s.n+s.l ≤ k := ⟨generated_bound k s,generated_coverage s k⟩
 theorem fresh_diagonal (k : Nat) (s : Subshell) (h : s ∈ diagonal (k+1)) : s ∉ generate k := by
  intro hm
  have hb := generated_bound k s hm
  have he := diagonal_key (k+1) s h
  omega
 theorem growth_order (k : Nat) (a b : Subshell) (ha : a ∈ generate k) (hb : b ∈ diagonal (k+1)) : Before a b := by
  have h := generated_bound k a ha
  have j := diagonal_key (k+1) b hb
  exact Or.inl (by omega)
end SignalY.GenerationBoundary