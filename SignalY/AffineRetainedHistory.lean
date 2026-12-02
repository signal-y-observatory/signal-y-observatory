import SignalY.AffineFiniteRecovery

open SignalY.Recovery SignalY.RecursiveAffine SignalY.AffineProjection
open SignalY.ThreeLatticeSequence SignalY.AffineFiniteRecovery

namespace SignalY.AffineRetainedHistory

-- The retained value is the exact encoded source word keyed by its projected parent.
def Retains {A B : Type} {root : Tracework.Rel A B}
    {n k : Nat} (s : LockedState A B root (k+n))
    (record : Word n → Nat) : Prop :=
  ∀ w, s.carrier w → record (truncate n k w) = encode (k+n) w

def reconstruct (n k : Nat) (record : Word n → Nat) (p : Word n) :
    Word (k+n) := decode (k+n) (record p)

theorem reconstruct_member {A B : Type} {root : Tracework.Rel A B}
    {n k : Nat} (s : LockedState A B root (k+n))
    (record : Word n → Nat) (hr : Retains s record)
    (w : Word (k+n)) (hw : s.carrier w) :
    reconstruct n k record (truncate n k w) = w := by
  unfold reconstruct
  rw [hr w hw]
  exact recover (k+n) w

theorem retained_step
    {A B : Type} {root : Tracework.Rel A B}
    {n k : Nat} (s : LockedState A B root (k+n))
    (hs : Closed s.carrier) (record : Word n → Nat)
    (hr : Retains s record) :
    Recovering s (advance (n:=n) (k:=k) s)
      (truncate n k) (reconstruct n k record) := by
  exact Recovering.next s (advance (n:=n) (k:=k) s) id id
    (reconstruct n k record) hs (reconstruct_member s record hr)
    (Recovering.done (advance (n:=n) (k:=k) s))

inductive Recorded {A B : Type} {root : Tracework.Rel A B} :
    {n : Nat} → LockedState A B root n →
    {m : Nat} → LockedState A B root m →
    (Word n → Word m) → (Word m → Word n) → Prop where
  | done {n : Nat} (s : LockedState A B root n) : Recorded s s id id
  | next {n k m : Nat} (s : LockedState A B root (k+n))
      (t : LockedState A B root m)
      (forward : Word n → Word m) (restore : Word m → Word n)
      (record : Word n → Nat)
      (hs : Closed s.carrier) (hr : Retains s record)
      (h : Recorded (advance (n:=n) (k:=k) s) t forward restore) :
      Recorded s t (fun w => forward (truncate n k w))
        (fun p => reconstruct n k record (restore p))

theorem recorded_to_recovering {A B : Type} {root : Tracework.Rel A B}
    {n m : Nat} {s : LockedState A B root n}
    {t : LockedState A B root m}
    {forward : Word n → Word m} {restore : Word m → Word n}
    (h : Recorded s t forward restore) : Recovering s t forward restore := by
  induction h with
  | done s => exact Recovering.done s
  | next s t forward restore record hs hr h ih =>
      exact Recovering.next s t forward restore
        (reconstruct _ _ record) hs (reconstruct_member s record hr) ih

theorem recorded_roundtrip {A B : Type} {root : Tracework.Rel A B}
    {n m : Nat} {s : LockedState A B root n}
    {t : LockedState A B root m}
    {forward : Word n → Word m} {restore : Word m → Word n}
    (h : Recorded s t forward restore) :
    (∀ w, s.carrier w → t.carrier (forward w) ∧ restore (forward w) = w) ∧
    (∀ p, t.carrier p → s.carrier (restore p) ∧ forward (restore p) = p) := by
  exact recover_all (recorded_to_recovering h)


theorem retained_no_collision {A B : Type} {root : Tracework.Rel A B}
    {n k : Nat} (s : LockedState A B root (k+n))
    (record : Word n → Nat) (hr : Retains s record)
    (a b : Word (k+n)) (ha : s.carrier a) (hb : s.carrier b)
    (he : truncate n k a = truncate n k b) : a = b := by
  have h1 := reconstruct_member s record hr a ha
  have h2 := reconstruct_member s record hr b hb
  calc
    a = reconstruct n k record (truncate n k a) := h1.symm
    _ = reconstruct n k record (truncate n k b) := congrArg _ he
    _ = b := h2

#print axioms retained_no_collision
#print axioms reconstruct_member
#print axioms retained_step
#print axioms recorded_to_recovering
#print axioms recorded_roundtrip
end SignalY.AffineRetainedHistory
