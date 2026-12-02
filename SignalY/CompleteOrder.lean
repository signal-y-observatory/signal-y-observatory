import SignalY.DiagonalProof
namespace SignalY.CompleteOrder
open SignalY.PeriodicFilling SignalY.GeneratedSequence SignalY.SubshellOrder SignalY.GlobalOrder SignalY.DiagonalProof
 theorem range_order (k : Nat) : List.Pairwise (fun a b : Nat => a < b) (List.range k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ,List.pairwise_append]
    refine ⟨ih,by simp,?_⟩
    intro a ha b hb
    have h := List.mem_range.mp ha
    simp at hb
    omega
 theorem diagonal_order (k : Nat) : List.Pairwise Before (diagonal k) := filtered_order k _ (range_order (k+1))
 theorem complete_order (k : Nat) : List.Pairwise Before (generate k) := global_order (fun j => diagonal_order (j+1)) k
 theorem complete_unique (k : Nat) : (generate k).Nodup := ordered_unique _ (complete_order k)
end SignalY.CompleteOrder