import SignalY.RecursiveContinuity
namespace SignalY.RelationalContinuity
open SignalY.Recovery SignalY.RecursiveContinuity
 def restore (n : Nat) (w : Word n) : Word n := decode n (replay (pack n (encode n w)))
 theorem restore_identity (n : Nat) (w : Word n) : restore n w = w := word_replay n w
 theorem restore_movement (n : Nat) (a b : Word n) : restore n (wordThird a b) = wordThird (restore n a) (restore n b) := by
  simp only [restore_identity]
 theorem restore_observation (n : Nat) (w : Word n) (i j : Fin n) : tetraRead (restore n w) i j = tetraRead w i j := by
  rw [restore_identity]
 theorem restore_parent (n k : Nat) (w : Word (k+n)) : truncate n k (restore (k+n) w) = restore n (truncate n k w) := by
  simp only [restore_identity]
end SignalY.RelationalContinuity