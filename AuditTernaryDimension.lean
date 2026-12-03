import AuditTernaryMovementBasis
namespace SignalY.Audit.TernaryRule
open Tracework.RecursiveGrowth

theorem independent_dimension {n k : Nat} (v : Columns n k) (h : independent v) :
    k ≤ n := by
  have hs := span_list_count v h
  have hsub : spanList v ⊆ ambientList n := fun x _ => ambient_exact n x
  have hl := List.Nodup.length_le_of_subset hs.1 hsub
  have ha : (ambientList n).length = 3^n := List.length_ofFn
  rw [hs.2,ha] at hl
  apply Classical.byContradiction
  intro hn
  have hlt : n < k := by omega
  have hp : 3^n < 3^k := Nat.pow_lt_pow_right (by decide) hlt
  omega

theorem kernel_dimension_step {n : Nat} (p : Rule n) (r : Space n) :
    collisionKernel p n r ↔ collisionKernel p (n+1) r := by
  constructor
  · exact kernel_step p n r
  · intro hz
    apply Classical.byContradiction
    intro hn
    have hh : ¬ collisionKernel p (n+1-1) r := by simpa using hn
    have hi := movement_independent p (n+1) r hz hh
    have hd := independent_dimension _ hi
    omega

theorem kernel_dimension_stable {n : Nat} (p : Rule n) (s : Nat) (r : Space n) :
    collisionKernel p n r ↔ collisionKernel p (n+s) r :=
  kernel_stable p n (kernel_dimension_step p) s r

theorem collision_dimension_stable {n : Nat} (p : Rule n) (s : Nat) (a b : Space n) :
    iterateEval p n a=iterateEval p n b ↔ iterateEval p (n+s) a=iterateEval p (n+s) b :=
  (iterate_collision p n a b).trans
    ((kernel_dimension_stable p s (displacement a b)).trans (iterate_collision p (n+s) a b).symm)

#print axioms independent_dimension
#print axioms kernel_dimension_step
#print axioms kernel_dimension_stable
#print axioms collision_dimension_stable
end SignalY.Audit.TernaryRule