import SignalY.GlobalOrder
namespace SignalY.DiagonalProof
open SignalY.PeriodicFilling SignalY.GeneratedSequence SignalY.SubshellOrder SignalY.GlobalOrder
 theorem filtered_order (k : Nat) (xs : List Nat) (h : List.Pairwise (fun a b => a < b) xs) : List.Pairwise Before (xs.filterMap fun n => if hv : k-n < n then some (⟨n,k-n,hv⟩ : Subshell) else none) := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    rw [List.pairwise_cons] at h
    simp only [List.filterMap_cons]
    split
    · exact ih h.2
    · rename_i b0 hv
      split at hv <;> try contradiction
      have hh := Option.some.inj hv
      subst b0
      rw [List.pairwise_cons]
      refine ⟨?_,ih h.2⟩
      intro b hb
      obtain ⟨n,hn,he⟩ := List.mem_filterMap.mp hb
      split at he
      · have hh := Option.some.inj he
        subst b
        unfold Before
        dsimp
        have hl := h.1 n hn
        omega
      · contradiction
end SignalY.DiagonalProof