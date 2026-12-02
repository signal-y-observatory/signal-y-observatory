import SignalY.AffineReceiptLedger

open SignalY.Recovery SignalY.RecursiveAffine SignalY.AffineProjection
open SignalY.ThreeLatticeSequence

namespace SignalY.AffineReceiptAncestry
open GuardedHistory SignalY.AffinePathWitness SignalY.AffinePathComposition
open SignalY.AffineReceiptLedger

-- An ancestry witness links one source receipt, an intermediate parent,
-- and the final parent through the already-verified Signal Y movements.
def Ancestor {A B : Type} {root : Tracework.Rel A B}
    {m n l : Nat} (p : Path m n) (q : Path n l)
    (s : LockedState A B root m) (x : Word l) (a : Nat) : Prop :=
  ∃ w : Word m, ∃ y : Word n,
    s.carrier w ∧ move p w = y ∧ move q y = x ∧ address m w = a

theorem receipt_ancestor_iff {A B : Type} {root : Tracework.Rel A B}
    {m n l : Nat} (p : Path m n) (q : Path n l)
    (s : LockedState A B root m) (x : Word l) (a : Nat) :
    a ∈ receipts (append p q) s x ↔ Ancestor p q s x a := by
  rw [receipt_compose]
  constructor
  · rintro ⟨y,ha,hq⟩
    obtain ⟨w,hw,hy,he⟩ := (receipt_member_iff p s y a).mp ha
    exact ⟨w,y,hw,hy,hq,he⟩
  · rintro ⟨w,y,hw,hy,hq,he⟩
    exact ⟨y,(receipt_member_iff p s y a).mpr ⟨w,hw,hy,he⟩,hq⟩

theorem replay_ancestry {A B : Type} {root : Tracework.Rel A B}
    {m n l : Nat} (p : Path m n) (q : Path n l)
    (s : LockedState A B root m) (x : Word l) (a : Nat)
    (ha : a ∈ receipts (append p q) s x) :
    s.carrier (decode m a) ∧
    move q (move p (decode m a)) = x ∧
    address m (decode m a) = a := by
  obtain ⟨hw,hm,he⟩ := replay_sound (append p q) s x a ha
  exact ⟨hw, (move_append p q (decode m a)).symm ▸ hm, he⟩

theorem ancestry_complete {A B : Type} {root : Tracework.Rel A B}
    {m n l : Nat} (p : Path m n) (q : Path n l)
    (s : LockedState A B root m) (w : Word m)
    (hw : s.carrier w) :
    Ancestor p q s (move q (move p w)) (address m w) := by
  exact ⟨w, move p w, hw, rfl, rfl, rfl⟩

theorem ordered_receipts_assoc {A B : Type} {root : Tracework.Rel A B}
    {m n l h : Nat} (p : Path m n) (q : Path n l) (r : Path l h)
    (s : LockedState A B root m) (x : Word h) :
    receipts (append (append p q) r) s x =
      receipts (append p (append q r)) s x := by
  rw [SignalY.AffinePathAssociativity.append_assoc]

theorem ancestry_split_assoc {A B : Type} {root : Tracework.Rel A B}
    {m n l h : Nat} (p : Path m n) (q : Path n l) (r : Path l h)
    (s : LockedState A B root m) (x : Word h) (a : Nat) :
    Ancestor (append p q) r s x a ↔
      Ancestor p (append q r) s x a := by
  rw [← receipt_ancestor_iff, ← receipt_ancestor_iff]
  exact receipt_assoc p q r s x a

theorem locked_ancestry_replay {A B : Type} {root : Tracework.Rel A B}
    {m n l : Nat} (p : Path m n) (q : Path n l)
    (s : LockedState A B root m) (hs : Closed s.carrier) (x : Word l) :
    (lockedMove q (lockedMove p s)).relation = root ∧
    ((lockedMove q (lockedMove p s)).carrier x ↔
      ∃ a : Nat, Ancestor p q s x a) := by
  have h := locked_receipt_replay (append p q) s hs x
  rw [locked_append p q s] at h
  refine ⟨h.1, ?_⟩
  exact h.2.trans (exists_congr (fun a => receipt_ancestor_iff p q s x a))

#print axioms receipt_ancestor_iff
#print axioms replay_ancestry
#print axioms ancestry_complete
#print axioms ordered_receipts_assoc
#print axioms ancestry_split_assoc
#print axioms locked_ancestry_replay
end SignalY.AffineReceiptAncestry
