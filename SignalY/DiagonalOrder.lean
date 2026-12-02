import SignalY.SubshellOrder
namespace SignalY.DiagonalOrder
open SignalY.PeriodicFilling SignalY.GeneratedSequence SignalY.SubshellOrder
 theorem diagonal_key (k : Nat) (s : Subshell) (h : s ∈ diagonal k) : s.n+s.l = k := by
  unfold diagonal at h
  obtain ⟨n,hn,he⟩ := List.mem_filterMap.mp h
  have hb := List.mem_range.mp hn
  split at he
  · rename_i hv
    have hs := Option.some.inj he
    subst s
    dsimp
    omega
  · contradiction
 theorem diagonal_before (k j : Nat) (a b : Subshell) (ha : a ∈ diagonal k) (hb : b ∈ diagonal j) (h : k < j) : Before a b := by
  exact Or.inl (by rw [diagonal_key k a ha,diagonal_key j b hb]; exact h)
 theorem diagonal_disjoint (k j : Nat) (s : Subshell) (h : k ≠ j) (ha : s ∈ diagonal k) : s ∉ diagonal j := by
  intro hb
  exact h ((diagonal_key k s ha).symm.trans (diagonal_key j s hb))
end SignalY.DiagonalOrder