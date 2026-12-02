import SignalYExternal.Proof036
open SignalY.Recovery SignalY.ThreeLatticeSequence
namespace ExternalAudit017
 theorem lockedNested {n k : Nat} (base : Nat) (xs ys : List Nat)
    (root : Tracework.Rel Nat Nat) (s : LockedState Nat Nat root (k+n))
    (hb : base <= 9) (hl : xs.length = ys.length)
    (hx : forall a, a ∈ xs -> a < base) (hy : forall a, a ∈ ys -> a < base)
    (he : decode (2*xs.length) (nested base xs) = decode (2*xs.length) (nested base ys)) :
    xs = ys ∧ (advance s).relation = root :=
  ⟨autoFaithful base xs ys hb hl hx hy he, advance_locked s⟩
#print axioms lockedNested
end ExternalAudit017
namespace ExternalAudit017
 def nestedRoot (base : Nat) (xs : List Nat) : Tracework.Rel Nat (List Nat) := fun i ys => i = nested base xs ∧ ys = xs
 theorem lockedNestedRecovery {n k : Nat} (base : Nat) (xs ys : List Nat)
    (s : LockedState Nat (List Nat) (nestedRoot base xs) (k+n))
    (hb : base <= 9) (hl : xs.length = ys.length)
    (hx : forall a, a ∈ xs -> a < base) (hy : forall a, a ∈ ys -> a < base)
    (he : decode (2*xs.length) (nested base xs) = decode (2*xs.length) (nested base ys)) :
    (advance s).relation (nested base ys) ys := by
  have h := autoFaithful base xs ys hb hl hx hy he
  subst ys
  rw [advance_locked s]
  exact ⟨rfl,rfl⟩
#print axioms lockedNestedRecovery
end ExternalAudit017