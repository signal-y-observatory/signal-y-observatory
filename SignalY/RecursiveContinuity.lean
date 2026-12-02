import SignalY.Continuity
namespace SignalY.RecursiveContinuity
open SignalY.Recovery
 def pack : Nat -> Nat -> List Nat
 | 0, _ => []
 | n+1, r => r % 3 :: pack n (r / 3)
 def replay : List Nat -> Nat
 | [] => 0
 | a :: rest => a + 3 * replay rest
 theorem replay_pack : forall n r, replay (pack n r) = r % 3^n := by
  intro n
  induction n with
  | zero => intro r; simp [pack, replay, Nat.mod_one]
  | succ n ih =>
    intro r
    simp only [pack, replay, ih, Nat.pow_succ]
    rw [Nat.mul_comm (3^n) 3, Nat.mod_mul]
 theorem word_replay (n : Nat) (w : Word n) : decode n (replay (pack n (encode n w))) = w := by
  rw [replay_pack, Nat.mod_eq_of_lt (bounded n w)]
  exact recover n w
end SignalY.RecursiveContinuity