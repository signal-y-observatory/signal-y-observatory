import SignalY.GenerationBoundary
namespace SignalY.InternalOrder
open SignalY.PeriodicFilling SignalY.GeneratedSequence SignalY.DiagonalOrder SignalY.SubshellOrder
 theorem internal_before (k : Nat) (a b : Subshell) (ha : a ∈ diagonal k) (hb : b ∈ diagonal k) (h : a.n < b.n) : Before a b := by
  exact Or.inr ⟨(diagonal_key k a ha).trans (diagonal_key k b hb).symm,h⟩
 theorem internal_identity (k : Nat) (a b : Subshell) (ha : a ∈ diagonal k) (hb : b ∈ diagonal k) (h : a.n = b.n) : a = b := by
  apply key_identity
  unfold key
  rw [diagonal_key k a ha,diagonal_key k b hb,h]
end SignalY.InternalOrder