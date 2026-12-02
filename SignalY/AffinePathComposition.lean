import SignalY.AffinePathWitness

open SignalY.Recovery SignalY.RecursiveAffine SignalY.AffineProjection
open SignalY.ThreeLatticeSequence

namespace SignalY.AffinePathComposition
open GuardedHistory SignalY.AffinePathWitness

-- Compose the same typed Signal Y path, without introducing a new carrier model.
def append {m n l : Nat} (p : Path m n) (q : Path n l) : Path m l :=
  match q with
  | .nil _ => p
  | .step k prev => .step k (append p prev)

theorem move_append {m n l : Nat} (p : Path m n) (q : Path n l)
    (w : Word m) : move (append p q) w = move q (move p w) := by
  induction q with
  | nil => rfl
  | step k prev ih =>
      change truncate _ k (move (append p prev) w) =
        truncate _ k (move prev (move p w))
      rw [ih]

theorem locked_append {A B : Type} {root : Tracework.Rel A B}
    {m n l : Nat} (p : Path m n) (q : Path n l)
    (s : LockedState A B root m) :
    lockedMove (append p q) s = lockedMove q (lockedMove p s) := by
  induction q with
  | nil => rfl
  | step k prev ih =>
      change advance (lockedMove (append p prev) s) =
        advance (lockedMove prev (lockedMove p s))
      rw [ih]

theorem bundle_compose {A B : Type} {root : Tracework.Rel A B}
    {m n l : Nat} (p : Path m n) (q : Path n l)
    (s : LockedState A B root m) (x : Word l) (w : Word m) :
    w ∈ members (append p q) s x ↔
      ∃ y : Word n, w ∈ members p s y ∧ move q y = x := by
  rw [mem_members_iff, move_append]
  constructor
  · rintro ⟨hw,he⟩
    exact ⟨move p w, (mem_members_iff p s _ w).mpr ⟨hw,rfl⟩, he⟩
  · rintro ⟨y,hw,hy⟩
    obtain ⟨hs,he⟩ := (mem_members_iff p s y w).mp hw
    exact ⟨hs,by rw [he,hy]⟩

theorem locked_bundle_composition {A B : Type} {root : Tracework.Rel A B}
    {m n l : Nat} (p : Path m n) (q : Path n l)
    (s : LockedState A B root m) (hs : Closed s.carrier) (x : Word l) :
    (lockedMove q (lockedMove p s)).relation = root ∧
    ((lockedMove q (lockedMove p s)).carrier x ↔
      ∃ w : Word m, ∃ y : Word n,
        w ∈ members p s y ∧ move q y = x) := by
  constructor
  · exact GuardedHistory.locked_history q (lockedMove p s)
  · rw [← locked_append p q s]
    rw [SignalY.AffinePathWitness.path_source_iff (append p q) s hs x]
    constructor
    · rintro ⟨w,hw,he⟩
      have hm : w ∈ members (append p q) s x :=
        (mem_members_iff (append p q) s x w).mpr ⟨hw,he⟩
      obtain ⟨y,hwy,hy⟩ := (bundle_compose p q s x w).mp hm
      exact ⟨w,y,hwy,hy⟩
    · rintro ⟨w,y,hwy,hy⟩
      have hm : w ∈ members (append p q) s x :=
        (bundle_compose p q s x w).mpr ⟨y,hwy,hy⟩
      exact ⟨w,(mem_members_iff (append p q) s x w).mp hm⟩

#print axioms move_append
#print axioms locked_append
#print axioms bundle_compose
#print axioms locked_bundle_composition
end SignalY.AffinePathComposition
