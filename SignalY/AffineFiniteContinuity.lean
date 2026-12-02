import SignalY.AffineLockedContinuity

open SignalY.Recovery SignalY.RecursiveAffine SignalY.AffineProjection
open SignalY.ThreeLatticeSequence

namespace SignalY.AffineFiniteContinuity

inductive Steps {A B : Type} {root : Tracework.Rel A B} :
    {n : Nat} → LockedState A B root n → {m : Nat} → LockedState A B root m → Prop where
  | done {n : Nat} (s : LockedState A B root n) : Steps s s
  | next {n k m : Nat} (s : LockedState A B root (k+n))
      (t : LockedState A B root m) (h : Steps (advance (n:=n) (k:=k) s) t) : Steps s t

theorem final_locked {A B : Type} {root : Tracework.Rel A B}
    {n m : Nat} {s : LockedState A B root n} {t : LockedState A B root m}
    (_h : Steps s t) : t.relation = root := by
  exact t.identity

theorem next_is_exact_affine {A B : Type} {root : Tracework.Rel A B}
    {n k : Nat} (s : LockedState A B root (k+n)) (p : Word n) :
    (exactStage n k s.carrier p ↔ (advance (n:=n) (k:=k) s).carrier p) ∧
    ((advance (n:=n) (k:=k) s).carrier p ↔ Hull (Image n k s.carrier) p) := by
  exact (SignalY.AffineLockedLattice.locked_exact_affine s p).2

theorem closed_final {A B : Type} {root : Tracework.Rel A B}
    {n m : Nat} {s : LockedState A B root n} {t : LockedState A B root m}
    (h : Steps s t) (hs : Closed s.carrier) : Closed t.carrier := by
  induction h with
  | done s => exact hs
  | next s t h ih =>
      apply ih
      exact cycle_closed _ _ s.carrier


theorem closed_after_step {A B : Type} {root : Tracework.Rel A B}
    {n k m : Nat} (s : LockedState A B root (k+n))
    (t : LockedState A B root m)
    (h : Steps (advance (n:=n) (k:=k) s) t) : Closed t.carrier := by
  exact closed_final h (cycle_closed n k s.carrier)

theorem steps_trans {A B : Type} {root : Tracework.Rel A B}
    {n m l : Nat} {s : LockedState A B root n}
    {t : LockedState A B root m} {u : LockedState A B root l}
    (h : Steps s t) (g : Steps t u) : Steps s u := by
  induction h with
  | done _ => exact g
  | next s t h ih => exact Steps.next s u (ih g)

#print axioms closed_after_step
#print axioms steps_trans
#print axioms final_locked
#print axioms next_is_exact_affine
#print axioms closed_final

end SignalY.AffineFiniteContinuity
