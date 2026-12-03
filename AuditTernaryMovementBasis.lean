import AuditTernaryStabilization
namespace SignalY.Audit.TernaryRule
open Tracework.RecursiveGrowth
def movementColumns {n : Nat} (p : Rule n) (r : Space n) : (k : Nat) → Columns n k
  | 0 => fun _ j => Fin.elim0 j
  | k+1 => extend (movementColumns p (linear p r) k) r

theorem movement_shift {n : Nat} (p : Rule n) (r : Space n) (k : Nat) (x : Space k) :
    linear p (spanMap (movementColumns p r k) x) =
      spanMap (movementColumns p (linear p r) k) x := by
  induction k generalizing r with
  | zero =>
    change linear p (zero n) = zero n
    exact span_zero p.matrix
  | succ k ih =>
    have e (a : Space n) : spanMap (movementColumns p a (k+1)) x =
        fun i => a i*x 0 + spanMap (movementColumns p (linear p a) k) (fun j => x j.succ) i := rfl
    rw [e,e,linear_add]
    funext i
    rw [ih]
    have q : (fun i => r i*x 0) = (fun i => x 0*r i) := by
      funext i
      exact (by decide : ∀ a b : Fin 3, a*b=b*a) _ _
    rw [q]
    change spanMap p.matrix (fun i => x 0*r i) i + _ = _
    rw [span_scale]
    exact congrArg (fun z : Fin 3 => z + spanMap (movementColumns p (linear p (linear p r)) k) (fun j => x j.succ) i)
      ((by decide : ∀ a b : Fin 3, a*b=b*a) _ _)

theorem movement_iterate {n : Nat} (p : Rule n) (r : Space n) (k s : Nat) (x : Space k) :
    iterateLinear p s (spanMap (movementColumns p r k) x) =
      spanMap (movementColumns p (iterateLinear p s r) k) x := by
  induction s with
  | zero => rfl
  | succ s ih =>
    change linear p (iterateLinear p s (spanMap (movementColumns p r k) x)) = _
    rw [ih,movement_shift]
    rfl
theorem movement_zero {n : Nat} (p : Rule n) (k : Nat) (x : Space k) :
    spanMap (movementColumns p (zero n) k) x = zero n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext i
    change (0 : Fin 3)*x 0 + spanMap (movementColumns p (linear p (zero n)) k) (fun j => x j.succ) i = 0
    have hz : linear p (zero n)=zero n := span_zero p.matrix
    rw [hz,ih]
    exact (by decide : ∀ a : Fin 3, 0*a+0=0) _
theorem movement_independent {n : Nat} (p : Rule n) (k : Nat) (r : Space n)
    (hz : collisionKernel p k r) (hn : ¬ collisionKernel p (k-1) r) :
    independent (movementColumns p r k) := by
  induction k generalizing r with
  | zero =>
    intro a b _
    funext j
    exact Fin.elim0 j
  | succ k ih =>
    change independent (extend (movementColumns p (linear p r) k) r)
    have htail : collisionKernel p k (linear p r) := (kernel_preimage p k r).1 hz
    have hind : independent (movementColumns p (linear p r) k) := by
      cases k with
      | zero => intro a b _; funext j; exact Fin.elim0 j
      | succ k =>
        apply ih (linear p r) htail
        intro h
        exact hn ((kernel_preimage p k r).2 h)
    apply (independent_extend _ _ hind).2
    rintro ⟨x,e⟩
    apply hn
    change iterateLinear p k r=zero n
    rw [← e,movement_iterate]
    change iterateLinear p k (linear p r)=zero n at htail
    rw [htail,movement_zero]
#print axioms movement_independent
end SignalY.Audit.TernaryRule