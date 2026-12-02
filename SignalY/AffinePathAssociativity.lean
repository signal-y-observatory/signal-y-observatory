import SignalY.AffinePathComposition

open SignalY.Recovery SignalY.RecursiveAffine SignalY.AffineProjection
open SignalY.ThreeLatticeSequence

namespace SignalY.AffinePathAssociativity
open GuardedHistory SignalY.AffinePathWitness SignalY.AffinePathComposition

theorem append_assoc {m n l h : Nat}
    (p : Path m n) (q : Path n l) (r : Path l h) :
    append (append p q) r = append p (append q r) := by
  induction r with
  | nil => rfl
  | step k prev ih =>
      change Path.step k (append (append p q) prev) =
        Path.step k (append p (append q prev))
      rw [ih]

theorem movement_assoc {m n l h : Nat}
    (p : Path m n) (q : Path n l) (r : Path l h)
    (w : Word m) :
    move (append (append p q) r) w =
      move r (move q (move p w)) := by
  rw [move_append, move_append]

theorem locked_assoc {A B : Type} {root : Tracework.Rel A B}
    {m n l h : Nat} (p : Path m n) (q : Path n l) (r : Path l h)
    (s : LockedState A B root m) :
    lockedMove (append (append p q) r) s =
      lockedMove r (lockedMove q (lockedMove p s)) := by
  rw [locked_append, locked_append]

theorem bundle_assoc {A B : Type} {root : Tracework.Rel A B}
    {m n l h : Nat} (p : Path m n) (q : Path n l) (r : Path l h)
    (s : LockedState A B root m) (x : Word h) (w : Word m) :
    (w ∈ members (append (append p q) r) s x ↔
      w ∈ members (append p (append q r)) s x) := by
  rw [append_assoc]

theorem nested_bundle {A B : Type} {root : Tracework.Rel A B}
    {m n l h : Nat} (p : Path m n) (q : Path n l) (r : Path l h)
    (s : LockedState A B root m) (x : Word h) (w : Word m) :
    w ∈ members (append (append p q) r) s x ↔
      ∃ y : Word n, ∃ z : Word l,
        w ∈ members p s y ∧ move q y = z ∧ move r z = x := by
  rw [bundle_compose]
  constructor
  · rintro ⟨z,hz,hr⟩
    obtain ⟨y,hy,hq⟩ := (bundle_compose p q s z w).mp hz
    exact ⟨y,z,hy,hq,hr⟩
  · rintro ⟨y,z,hy,hq,hr⟩
    exact ⟨z,(bundle_compose p q s z w).mpr ⟨y,hy,hq⟩,hr⟩

theorem nested_locked_bundle {A B : Type} {root : Tracework.Rel A B}
    {m n l h : Nat} (p : Path m n) (q : Path n l) (r : Path l h)
    (s : LockedState A B root m) (hs : Closed s.carrier) (x : Word h) :
    (lockedMove r (lockedMove q (lockedMove p s))).relation = root ∧
    ((lockedMove r (lockedMove q (lockedMove p s))).carrier x ↔
      ∃ w : Word m, ∃ y : Word n, ∃ z : Word l,
        w ∈ members p s y ∧ move q y = z ∧ move r z = x) := by
  constructor
  · exact GuardedHistory.locked_history r (lockedMove q (lockedMove p s))
  · rw [← locked_assoc p q r s]
    rw [SignalY.AffinePathWitness.path_source_iff (append (append p q) r) s hs x]
    constructor
    · rintro ⟨w,hw,he⟩
      have hm : w ∈ members (append (append p q) r) s x :=
        (mem_members_iff (append (append p q) r) s x w).mpr ⟨hw,he⟩
      obtain ⟨y,z,hy,hq,hr⟩ := (nested_bundle p q r s x w).mp hm
      exact ⟨w,y,z,hy,hq,hr⟩
    · rintro ⟨w,y,z,hy,hq,hr⟩
      have hm : w ∈ members (append (append p q) r) s x :=
        (nested_bundle p q r s x w).mpr ⟨y,z,hy,hq,hr⟩
      exact ⟨w,(mem_members_iff (append (append p q) r) s x w).mp hm⟩

#print axioms append_assoc
#print axioms movement_assoc
#print axioms locked_assoc
#print axioms bundle_assoc
#print axioms nested_bundle
#print axioms nested_locked_bundle
end SignalY.AffinePathAssociativity
