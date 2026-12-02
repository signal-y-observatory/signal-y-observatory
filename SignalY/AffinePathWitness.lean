import SignalY.AffineTwoStepWitness
import SignalY.GuardedHistory

open SignalY.Recovery SignalY.RecursiveAffine SignalY.AffineProjection
open SignalY.ThreeLatticeSequence SignalY.AffineFiniteRecovery

namespace SignalY.AffinePathWitness

open GuardedHistory

theorem path_closed {A B : Type} {root : Tracework.Rel A B}
    {m n : Nat} (p : Path m n) (s : LockedState A B root m)
    (hs : Closed s.carrier) : Closed (lockedMove p s).carrier := by
  induction p with
  | nil => exact hs
  | step k prev ih => exact cycle_closed _ _ (lockedMove prev s).carrier

theorem path_exact {A B : Type} {root : Tracework.Rel A B}
    {m n : Nat} (p : Path m n) (s : LockedState A B root m)
    (hs : Closed s.carrier) (x : Word n) :
    (lockedMove p s).carrier x ↔ exactMove p s.carrier x := by
  induction p with
  | nil => rfl
  | step k prev ih =>
      change (advance (lockedMove prev s)).carrier x ↔
        Image _ k (exactMove prev s.carrier) x
      rw [step_membership_iff (lockedMove prev s) (path_closed prev s hs) x]
      constructor
      · rintro ⟨w,hw,he⟩
        exact ⟨w,(ih w).mp hw,he⟩
      · rintro ⟨w,hw,he⟩
        exact ⟨w,(ih w).mpr hw,he⟩

theorem path_source_iff {A B : Type} {root : Tracework.Rel A B}
    {m n : Nat} (p : Path m n) (s : LockedState A B root m)
    (hs : Closed s.carrier) (x : Word n) :
    (lockedMove p s).carrier x ↔
      ∃ w, s.carrier w ∧ move p w = x := by
  exact (path_exact p s hs x).trans (GuardedHistory.recover p s.carrier x)

noncomputable def members {A B : Type} {root : Tracework.Rel A B}
    {m n : Nat} (p : Path m n) (s : LockedState A B root m)
    (x : Word n) : List (Word m) := by
  classical
  exact ((List.range (3^m)).map (decode m)).filter
    (fun w => s.carrier w ∧ move p w = x)

theorem mem_members_iff {A B : Type} {root : Tracework.Rel A B}
    {m n : Nat} (p : Path m n) (s : LockedState A B root m)
    (x : Word n) (w : Word m) :
    w ∈ members p s x ↔ s.carrier w ∧ move p w = x := by
  classical
  simp only [members, List.mem_filter, decide_eq_true_eq]
  constructor
  · intro h; exact h.2
  · intro h
    constructor
    · apply List.mem_map.mpr
      exact ⟨encode m w, List.mem_range.mpr (bounded m w), recover m w⟩
    · exact h

theorem indexed_complete {A B : Type} {root : Tracework.Rel A B}
    {m n : Nat} (p : Path m n) (s : LockedState A B root m)
    (x : Word n) (w : Word m)
    (hw : s.carrier w) (he : move p w = x) :
    ∃ i : Fin (members p s x).length, (members p s x)[i] = w := by
  exact List.mem_iff_get.mp ((mem_members_iff p s x w).mpr ⟨hw,he⟩)

theorem indexed_sound {A B : Type} {root : Tracework.Rel A B}
    {m n : Nat} (p : Path m n) (s : LockedState A B root m)
    (x : Word n) (i : Fin (members p s x).length) :
    s.carrier ((members p s x)[i]) ∧
    move p ((members p s x)[i]) = x := by
  exact (mem_members_iff p s x _).mp (List.get_mem _ i)

theorem final_exact_fiber {A B : Type} {root : Tracework.Rel A B}
    {m n : Nat} (p : Path m n) (s : LockedState A B root m)
    (hs : Closed s.carrier) (x : Word n) :
    (lockedMove p s).carrier x ↔
      ∃ _i : Fin (members p s x).length, True := by
  rw [path_source_iff p s hs x]
  constructor
  · rintro ⟨w,hw,he⟩
    obtain ⟨i,_hi⟩ := indexed_complete p s x w hw he
    exact ⟨i,trivial⟩
  · rintro ⟨i,_⟩
    exact ⟨(members p s x)[i], (indexed_sound p s x i).1,
      (indexed_sound p s x i).2⟩

theorem indexed_replay {A B : Type} {root : Tracework.Rel A B}
    {m n : Nat} (p : Path m n) (s : LockedState A B root m)
    (x : Word n) (i : Fin (members p s x).length) :
    decode m (encode m ((members p s x)[i])) = (members p s x)[i] := by
  exact recover m _

theorem final_locked_and_indexed {A B : Type} {root : Tracework.Rel A B}
    {m n : Nat} (p : Path m n) (s : LockedState A B root m)
    (hs : Closed s.carrier) (x : Word n) :
    (lockedMove p s).relation = root ∧
    ((lockedMove p s).carrier x ↔
      ∃ _i : Fin (members p s x).length, True) := by
  exact ⟨GuardedHistory.locked_history p s,final_exact_fiber p s hs x⟩

#print axioms path_closed
#print axioms path_exact
#print axioms path_source_iff
#print axioms mem_members_iff
#print axioms indexed_complete
#print axioms indexed_sound
#print axioms final_exact_fiber
#print axioms indexed_replay
#print axioms final_locked_and_indexed
end SignalY.AffinePathWitness
