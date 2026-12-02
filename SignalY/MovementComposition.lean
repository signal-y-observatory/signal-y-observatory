import SignalY.MovementAdjunction
namespace SignalY.MovementComposition
open SignalY.Recovery SignalY.MovementBridge
 theorem nested_residue (n k j : Nat) (w : Word (j+(k+n))) : encode n (truncate n k (truncate (k+n) j w)) = encode (j+(k+n)) w % 3^n := by
  rw [connected_parent, connected_parent]
  exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 3 (by omega))
 theorem nested_relation (n k j : Nat) (w : Word (j+(k+n))) (p : Word n) : Tracework.comp (Parent (k+n) j) (Parent n k) w p <-> encode (j+(k+n)) w % 3^n = encode n p := by
  constructor
  . rintro ⟨q,hq,hp⟩
    change truncate (k+n) j w = q at hq
    change truncate n k q = p at hp
    rw [← nested_residue n k j w,hq,hp]
  . intro h
    refine ⟨truncate (k+n) j w,rfl,?_⟩
    change truncate n k (truncate (k+n) j w) = p
    have he := (nested_residue n k j w).trans h
    simpa only [recover] using congrArg (decode n) he
end SignalY.MovementComposition