import SignalY.InternalOrder
namespace SignalY.GlobalOrder
open SignalY.PeriodicFilling SignalY.GeneratedSequence SignalY.GenerationBoundary SignalY.SubshellOrder
 theorem append_order (k : Nat) (ha : List.Pairwise Before (generate k)) (hb : List.Pairwise Before (diagonal (k+1))) : List.Pairwise Before (generate (k+1)) := by
  rw [growth,List.pairwise_append]
  exact ⟨ha,hb,fun a h1 b h2 => growth_order k a b h1 h2⟩
 theorem global_order (h : forall k, List.Pairwise Before (diagonal (k+1))) (k : Nat) : List.Pairwise Before (generate k) := by
  induction k with
  | zero => simp [generate]
  | succ k ih => exact append_order k ih (h k)
 theorem ordered_unique (ss : List Subshell) (h : List.Pairwise Before ss) : ss.Nodup := by
  apply h.imp
  intro a b hab he
  subst b
  exact irreflexive a hab
end SignalY.GlobalOrder