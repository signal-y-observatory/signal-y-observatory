import SignalY.Projection
namespace SignalY.Recovery
open Tracework.RecursiveGrowth
 theorem affine_parent (n k : Nat) (x y : Word (k+n)) : truncate n k (wordThird x y) = wordThird (truncate n k x) (truncate n k y) := by
   have h : coords n (truncate n k (wordThird x y)) = coords n (wordThird (truncate n k x) (truncate n k y)) := by
     rw [coord_parent, affine_transport, affine, affine_transport, coord_parent, coord_parent]
   exact (word_coords n _).symm.trans ((congrArg (word n) h).trans (word_coords n _))
 theorem observation_parent (n k : Nat) (w : Word (k+n)) (i j : Fin n) (d : Fin 3) : observe (coords n (truncate n k w)) i j d = observe (coords (k+n) w) ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_left n k)⟩ ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_left n k)⟩ d := by
   rw [coord_parent]; rfl
end SignalY.Recovery
