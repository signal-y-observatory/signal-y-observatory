import SignalY.AdversarialTests
namespace SignalY.Continuity
open SignalY.Recovery
 def remainder (n k : Nat) (w : Word (k+n)) : Nat := encode (k+n) w / 3^n
 theorem reconstruct_child (n k : Nat) (w : Word (k+n)) : decode (k+n) (encode n (truncate n k w) + 3^n * remainder n k w) = w := by
  rw [connected_parent]
  unfold remainder
  rw [Nat.mod_add_div]
  exact recover _ _
 theorem retained_identity (n k : Nat) (a b : Word (k+n)) (hp : truncate n k a = truncate n k b) (hr : remainder n k a = remainder n k b) : a = b := by
  rw [<- reconstruct_child n k a, <- reconstruct_child n k b, hp, hr]
end SignalY.Continuity