import SignalY.AffinePathAssociativity

open SignalY.Recovery SignalY.RecursiveAffine SignalY.AffineProjection
open SignalY.ThreeLatticeSequence

namespace SignalY.AffineReceiptLedger
open GuardedHistory SignalY.AffinePathWitness SignalY.AffinePathComposition

-- Canonical, injective content identifier for a finite ternary word.
-- This models logical receipts; no cryptographic collision-resistance is claimed.
def address (m : Nat) (w : Word m) : Nat := encode m w

theorem address_injective {m : Nat} (a b : Word m)
    (h : address m a = address m b) : a = b := by
  have hd := congrArg (decode m) h
  simpa only [address, SignalY.Recovery.recover] using hd

-- The receipt ledger retains *every* indexed original witness for a final parent.
noncomputable def receipts {A B : Type} {root : Tracework.Rel A B}
    {m n : Nat} (p : Path m n) (s : LockedState A B root m)
    (x : Word n) : List Nat :=
  (members p s x).map (address m)

theorem receipt_member_iff {A B : Type} {root : Tracework.Rel A B}
    {m n : Nat} (p : Path m n) (s : LockedState A B root m)
    (x : Word n) (a : Nat) :
    a ∈ receipts p s x ↔ ∃ w : Word m,
      s.carrier w ∧ move p w = x ∧ address m w = a := by
  unfold receipts
  constructor
  · intro ha
    obtain ⟨w,hw,eq⟩ := List.mem_map.mp ha
    obtain ⟨hs,hm⟩ := (mem_members_iff p s x w).mp hw
    exact ⟨w,hs,hm,eq⟩
  · rintro ⟨w,hs,hm,eq⟩
    apply List.mem_map.mpr
    exact ⟨w,(mem_members_iff p s x w).mpr ⟨hs,hm⟩,eq⟩

theorem replay_sound {A B : Type} {root : Tracework.Rel A B}
    {m n : Nat} (p : Path m n) (s : LockedState A B root m)
    (x : Word n) (a : Nat) (ha : a ∈ receipts p s x) :
    s.carrier (decode m a) ∧ move p (decode m a) = x ∧
    address m (decode m a) = a := by
  obtain ⟨w,hs,hm,he⟩ := (receipt_member_iff p s x a).mp ha
  have hr : decode m a = w := by
    rw [← he]
    exact recover m w
  rw [hr]
  exact ⟨hs,hm,he⟩

theorem replay_complete {A B : Type} {root : Tracework.Rel A B}
    {m n : Nat} (p : Path m n) (s : LockedState A B root m)
    (w : Word m) (hw : s.carrier w) :
    address m w ∈ receipts p s (move p w) := by
  exact (receipt_member_iff p s (move p w) (address m w)).mpr ⟨w,hw,rfl,rfl⟩

theorem receipt_compose {A B : Type} {root : Tracework.Rel A B}
    {m n l : Nat} (p : Path m n) (q : Path n l)
    (s : LockedState A B root m) (x : Word l) (a : Nat) :
    a ∈ receipts (append p q) s x ↔
      ∃ y : Word n, a ∈ receipts p s y ∧ move q y = x := by
  rw [receipt_member_iff]
  constructor
  · rintro ⟨w,hs,hm,ha⟩
    rw [move_append] at hm
    exact ⟨move p w, (receipt_member_iff p s (move p w) a).mpr ⟨w,hs,rfl,ha⟩,hm⟩
  · rintro ⟨y,hy,hq⟩
    obtain ⟨w,hs,hm,ha⟩ := (receipt_member_iff p s y a).mp hy
    exact ⟨w,hs,by rw [move_append,hm,hq],ha⟩

theorem receipt_assoc {A B : Type} {root : Tracework.Rel A B}
    {m n l h : Nat} (p : Path m n) (q : Path n l) (r : Path l h)
    (s : LockedState A B root m) (x : Word h) (a : Nat) :
    (a ∈ receipts (append (append p q) r) s x ↔
     a ∈ receipts (append p (append q r)) s x) := by
  rw [SignalY.AffinePathAssociativity.append_assoc]

theorem locked_receipt_replay {A B : Type} {root : Tracework.Rel A B}
    {m n : Nat} (p : Path m n) (s : LockedState A B root m)
    (hs : Closed s.carrier) (x : Word n) :
    (lockedMove p s).relation = root ∧
    ((lockedMove p s).carrier x ↔ ∃ a : Nat, a ∈ receipts p s x) := by
  constructor
  · exact GuardedHistory.locked_history p s
  · rw [path_source_iff p s hs x]
    constructor
    · rintro ⟨w,hw,he⟩
      exact ⟨address m w, (receipt_member_iff p s x _).mpr ⟨w,hw,he,rfl⟩⟩
    · rintro ⟨a,ha⟩
      obtain ⟨w,hw,he,_⟩ := (receipt_member_iff p s x a).mp ha
      exact ⟨w,hw,he⟩

#print axioms address_injective
#print axioms receipt_member_iff
#print axioms replay_sound
#print axioms replay_complete
#print axioms receipt_compose
#print axioms receipt_assoc
#print axioms locked_receipt_replay
end SignalY.AffineReceiptLedger
