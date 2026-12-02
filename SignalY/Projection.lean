import SignalY.Coordinates
namespace SignalY.Recovery
open Tracework.RecursiveGrowth
 theorem coord_parent : ∀ n k (w : Word (k+n)), coords n (truncate n k w) = project (Nat.le_add_left n k) (coords (k+n) w) := by
   intro n
   induction n with
   | zero => intro k w; funext i; exact Fin.elim0 i
   | succ n ih =>
     intro k w
     funext i
     refine Fin.cases ?_ (fun j => ?_) i
     · rfl
     · exact congrFun (ih k w.2) j
 theorem unified_parent (n k : Nat) (w : Word (k+n)) :
    coords n (truncate n k w) = project (Nat.le_add_left n k) (coords (k+n) w) ∧
    encode n (truncate n k w) = encode (k+n) w % 3^n := ⟨coord_parent n k w, connected_parent n k w⟩
end SignalY.Recovery
