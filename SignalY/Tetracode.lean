import SignalY.Movement
namespace SignalY.Recovery
open Tracework.RecursiveGrowth
 def tetra (a b : Fin 3) (i : Fin 4) : Fin 3 := if i.val = 0 then a else if i.val = 1 then b else if i.val = 2 then a+b else a+b+b
 def tetraRead {n : Nat} (w : Word n) (i j : Fin n) : Space 4 := tetra (coords n w i) (coords n w j)
 theorem tetra_parent (n k : Nat) (w : Word (k+n)) (i j : Fin n) : tetraRead (truncate n k w) i j = tetraRead w ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_left n k)⟩ ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_left n k)⟩ := by
   unfold tetraRead
   rw [coord_parent]
   rfl
 theorem tetra_recover (a b : Fin 3) : tetra a b 0 = a ∧ tetra a b 1 = b := by decide +revert
 theorem tetra_two_positions : ∀ (a b c d : Fin 3) (i j : Fin 4), i ≠ j → tetra a b i = tetra c d i → tetra a b j = tetra c d j → a = c ∧ b = d := by decide
end SignalY.Recovery
