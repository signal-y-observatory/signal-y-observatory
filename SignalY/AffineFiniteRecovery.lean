import SignalY.AffineFiniteContinuity

open SignalY.Recovery SignalY.RecursiveAffine SignalY.AffineProjection
open SignalY.ThreeLatticeSequence

namespace SignalY.AffineFiniteRecovery

theorem step_membership_iff {A B : Type} {root : Tracework.Rel A B}
    {n k : Nat} (s : LockedState A B root (k+n))
    (hs : Closed s.carrier) (p : Word n) :
    (advance (n:=n) (k:=k) s).carrier p ↔
      ∃ w, s.carrier w ∧ truncate n k w = p := by
  rw [advance_alignment]
  constructor
  · intro h
    have hc : Closed (Image n k s.carrier) := image_closed n k s.carrier hs
    exact least _ _ hc (fun _ h => h) p h
  · intro h
    exact extensive _ p h

theorem step_reconstruct {A B : Type} {root : Tracework.Rel A B}
    {n k : Nat} (s : LockedState A B root (k+n))
    (hs : Closed s.carrier) (back : Word n → Word (k+n))
    (hback : ∀ w, s.carrier w → back (truncate n k w) = w)
    (p : Word n) (hp : (advance (n:=n) (k:=k) s).carrier p) :
    s.carrier (back p) ∧ truncate n k (back p) = p := by
  obtain ⟨w,hw,he⟩ := (step_membership_iff s hs p).mp hp
  have hb := hback w hw
  rw [he] at hb
  rw [hb]
  exact ⟨hw,he⟩

inductive Recovering {A B : Type} {root : Tracework.Rel A B} :
    {n : Nat} → LockedState A B root n →
    {m : Nat} → LockedState A B root m →
    (Word n → Word m) → (Word m → Word n) → Prop where
  | done {n : Nat} (s : LockedState A B root n) :
      Recovering s s id id
  | next {n k m : Nat} (s : LockedState A B root (k+n))
      (t : LockedState A B root m)
      (forward : Word n → Word m) (restore : Word m → Word n)
      (back : Word n → Word (k+n))
      (hs : Closed s.carrier)
      (hb : ∀ w, s.carrier w → back (truncate n k w) = w)
      (h : Recovering (advance (n:=n) (k:=k) s) t forward restore) :
      Recovering s t (fun w => forward (truncate n k w))
        (fun p => back (restore p))

theorem recover_all {A B : Type} {root : Tracework.Rel A B}
    {n m : Nat} {s : LockedState A B root n}
    {t : LockedState A B root m}
    {forward : Word n → Word m} {restore : Word m → Word n}
    (h : Recovering s t forward restore) :
    (∀ w, s.carrier w → t.carrier (forward w) ∧ restore (forward w) = w) ∧
    (∀ p, t.carrier p → s.carrier (restore p) ∧ forward (restore p) = p) := by
  induction h with
  | done s =>
      constructor
      · intro w hw; exact ⟨hw,rfl⟩
      · intro p hp; exact ⟨hp,rfl⟩
  | @next n k m s t forward restore back hs hb h ih =>
      constructor
      · intro w hw
        have hi : (advance (n:=n) (k:=k) s).carrier (truncate n k w) :=
          (step_membership_iff s hs _).mpr ⟨w,hw,rfl⟩
        obtain ⟨ht,hr⟩ := ih.1 _ hi
        exact ⟨ht, by simp [hr, hb w hw]⟩
      · intro p hp
        obtain ⟨ha,hr⟩ := ih.2 p hp
        obtain ⟨hs',he⟩ := step_reconstruct s hs back hb _ ha
        exact ⟨hs', by simp [he,hr]⟩


theorem forward_injective_on_carrier
    {A B : Type} {root : Tracework.Rel A B}
    {n m : Nat} {s : LockedState A B root n}
    {t : LockedState A B root m}
    {forward : Word n → Word m} {restore : Word m → Word n}
    (h : Recovering s t forward restore)
    (a b : Word n) (ha : s.carrier a) (hb : s.carrier b)
    (he : forward a = forward b) : a = b := by
  have hround := (recover_all h).1
  calc
    a = restore (forward a) := ((hround a ha).2).symm
    _ = restore (forward b) := congrArg restore he
    _ = b := (hround b hb).2

theorem recovering_steps
    {A B : Type} {root : Tracework.Rel A B}
    {n m : Nat} {s : LockedState A B root n}
    {t : LockedState A B root m}
    {forward : Word n → Word m} {restore : Word m → Word n}
    (h : Recovering s t forward restore) :
    SignalY.AffineFiniteContinuity.Steps s t := by
  induction h with
  | done s => exact SignalY.AffineFiniteContinuity.Steps.done s
  | next s t forward restore back hs hb h ih =>
      exact SignalY.AffineFiniteContinuity.Steps.next s t ih

#print axioms forward_injective_on_carrier
#print axioms recovering_steps
#print axioms step_membership_iff
#print axioms step_reconstruct
#print axioms recover_all
end SignalY.AffineFiniteRecovery
