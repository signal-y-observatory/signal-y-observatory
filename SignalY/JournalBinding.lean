import SignalY.AffineLockBundle
namespace SignalY.JournalBinding
open SignalY.Recovery SignalY.Continuity SignalY.RecursiveAffine SignalY.AffineProjection SignalY.ThreeLatticeSequence
theorem journal_full_binding (n k : Nat) (s : Word (k+n) -> Prop) (w : Word (k+n)) (i j : Fin n) :
 And (decode (k+n) (encode n (truncate n k w) + 3^n * remainder n k w) = w)
 (And (exactStage n k s (truncate n k w) <-> Hull (Image n k s) (truncate n k w))
 (tetraRead (truncate n k w) i j = tetraRead w (Fin.mk i.val (Nat.lt_of_lt_of_le i.isLt (Nat.le_add_left n k))) (Fin.mk j.val (Nat.lt_of_lt_of_le j.isLt (Nat.le_add_left n k))))) :=
 And.intro (reconstruct_child n k w) (And.intro ((cycle n k s _).1.trans (cycle n k s _).2) (tetra_parent n k w i j))
#print axioms journal_full_binding

end SignalY.JournalBinding
