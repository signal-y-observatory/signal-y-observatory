import AuditTernaryCollision
namespace SignalY.Audit.TernaryRule
open Tracework.RecursiveGrowth
theorem iterateLinear_comm {n : Nat} (p : Rule n) (k : Nat) (r : Space n) :
    iterateLinear p k (linear p r) = linear p (iterateLinear p k r) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change linear p (iterateLinear p k (linear p r)) = linear p (linear p (iterateLinear p k r))
    rw [ih]
theorem kernel_preimage {n : Nat} (p : Rule n) (k : Nat) (r : Space n) :
    collisionKernel p (k+1) r ↔ collisionKernel p k (linear p r) := by
  unfold collisionKernel
  rw [iterateLinear_comm]
  rfl
theorem kernel_equal_step {n : Nat} (p : Rule n) (k : Nat)
    (h : ∀ r, collisionKernel p k r ↔ collisionKernel p (k+1) r) :
    ∀ r, collisionKernel p (k+1) r ↔ collisionKernel p (k+2) r := by
  intro r
  rw [kernel_preimage p k r,kernel_preimage p (k+1) r]
  exact h (linear p r)
theorem kernel_equal_shift {n : Nat} (p : Rule n) (k : Nat)
    (h : ∀ r, collisionKernel p k r ↔ collisionKernel p (k+1) r) (s : Nat) :
    ∀ r, collisionKernel p (k+s) r ↔ collisionKernel p (k+s+1) r := by
  induction s with
  | zero => exact h
  | succ s ih => exact kernel_equal_step p (k+s) ih
theorem kernel_stable {n : Nat} (p : Rule n) (k : Nat)
    (h : ∀ r, collisionKernel p k r ↔ collisionKernel p (k+1) r) (s : Nat) :
    ∀ r, collisionKernel p k r ↔ collisionKernel p (k+s) r := by
  induction s with
  | zero => intro r; rfl
  | succ s ih =>
    intro r
    exact (ih r).trans (kernel_equal_shift p k h s r)
#print axioms kernel_preimage
#print axioms kernel_equal_step
end SignalY.Audit.TernaryRule