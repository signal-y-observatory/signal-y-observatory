import AuditTernaryPeriod
namespace SignalY.Audit.TernaryRule
open Tracework.RecursiveGrowth
def collisionKernel {n : Nat} (p : Rule n) (k : Nat) (r : Space n) : Prop :=
  iterateLinear p k r = zero n

theorem iterate_collision {n : Nat} (p : Rule n) (k : Nat) (a b : Space n) :
    iterateEval p k a = iterateEval p k b ↔ collisionKernel p k (displacement a b) := by
  unfold collisionKernel
  rw [← iterate_displacement]
  exact (displacement_zero _ _).symm

theorem kernel_origin {n : Nat} (p : Rule n) (r : Space n) :
    collisionKernel p 0 r ↔ r=zero n := Iff.rfl

theorem kernel_step {n : Nat} (p : Rule n) (k : Nat) (r : Space n) :
    collisionKernel p k r → collisionKernel p (k+1) r := by
  intro h
  change linear p (iterateLinear p k r)=zero n
  change iterateLinear p k r=zero n at h
  rw [h]
  exact span_zero p.matrix

theorem kernel_nested {n : Nat} (p : Rule n) (k s : Nat) (r : Space n) :
    collisionKernel p k r → collisionKernel p (k+s) r := by
  intro h
  induction s with
  | zero => exact h
  | succ s ih => exact kernel_step p (k+s) r ih

theorem collision_persistent {n : Nat} (p : Rule n) (k s : Nat) (a b : Space n)
    (h : iterateEval p k a=iterateEval p k b) :
    iterateEval p (k+s) a=iterateEval p (k+s) b :=
  (iterate_collision p (k+s) a b).2
    (kernel_nested p k s _ ((iterate_collision p k a b).1 h))

theorem reversible_kernel {n : Nat} (p : Rule n) (h : Function.Injective (eval p)) (k : Nat) (r : Space n) :
    collisionKernel p k r ↔ r=zero n := by
  have e : displacement (zero n) r=r := by
    funext i
    exact (by decide : ∀ a : Fin 3, a-0=a) _
  have hiff := iterate_collision p k (zero n) r
  rw [e] at hiff
  rw [← hiff]
  constructor
  · intro q
    exact (iterate_reversible p h k q).symm
  · intro q
    rw [q]

#print axioms iterate_collision
#print axioms kernel_nested
#print axioms collision_persistent
#print axioms reversible_kernel
end SignalY.Audit.TernaryRule