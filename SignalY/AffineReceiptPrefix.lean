import SignalY.AffineReceiptAncestry

open SignalY.Recovery SignalY.RecursiveAffine SignalY.AffineProjection
open SignalY.ThreeLatticeSequence

namespace SignalY.AffineReceiptPrefix
open GuardedHistory SignalY.AffinePathWitness SignalY.AffinePathComposition
open SignalY.AffineReceiptLedger

-- Replay a retained original receipt to any intermediate prefix carrier.
def replayPrefix {m n : Nat} (p : Path m n) (a : Nat) : Word n :=
  move p (decode m a)

-- Explicit provenance: prefix p, suffix q, original receipt a, final parent x.
def PrefixReceipt {A B : Type} {root : Tracework.Rel A B}
    {m n l : Nat} (p : Path m n) (q : Path n l)
    (s : LockedState A B root m) (x : Word l) (a : Nat) : Prop :=
  a ∈ receipts (append p q) s x

theorem prefix_replay_sound {A B : Type} {root : Tracework.Rel A B}
    {m n l : Nat} (p : Path m n) (q : Path n l)
    (s : LockedState A B root m) (x : Word l) (a : Nat)
    (ha : PrefixReceipt p q s x a) :
    s.carrier (decode m a) ∧
    move p (decode m a) = replayPrefix p a ∧
    move q (replayPrefix p a) = x := by
  obtain ⟨hw,hm,_⟩ := SignalY.AffineReceiptAncestry.replay_ancestry p q s x a ha
  exact ⟨hw,rfl,hm⟩

theorem prefix_carrier {A B : Type} {root : Tracework.Rel A B}
    {m n l : Nat} (p : Path m n) (q : Path n l)
    (s : LockedState A B root m) (hs : Closed s.carrier)
    (x : Word l) (a : Nat) (ha : PrefixReceipt p q s x a) :
    (lockedMove p s).carrier (replayPrefix p a) ∧
    (lockedMove p s).relation = root := by
  have hw := (prefix_replay_sound p q s x a ha).1
  have hp := (path_source_iff p s hs (replayPrefix p a)).mpr
    ⟨decode m a, hw, rfl⟩
  exact ⟨hp,GuardedHistory.locked_history p s⟩

theorem prefix_suffix_replay {m n l : Nat}
    (p : Path m n) (q : Path n l) (a : Nat) :
    replayPrefix (append p q) a = move q (replayPrefix p a) := by
  exact move_append p q (decode m a)

theorem prefix_assoc {m n l h : Nat}
    (p : Path m n) (q : Path n l) (r : Path l h) (a : Nat) :
    replayPrefix (append (append p q) r) a =
      move r (move q (replayPrefix p a)) := by
  rw [prefix_suffix_replay, prefix_suffix_replay]

theorem prefix_receipt_membership {A B : Type} {root : Tracework.Rel A B}
    {m n l : Nat} (p : Path m n) (q : Path n l)
    (s : LockedState A B root m) (x : Word l) (a : Nat) :
    PrefixReceipt p q s x a ↔
      a ∈ receipts p s (replayPrefix p a) ∧
      move q (replayPrefix p a) = x := by
  constructor
  · intro h
    obtain ⟨hw,hm,he⟩ := SignalY.AffineReceiptAncestry.replay_ancestry p q s x a h
    have hc := replay_complete p s (decode m a) hw
    rw [he] at hc
    exact ⟨hc,hm⟩
  · rintro ⟨ha,hq⟩
    exact (receipt_compose p q s x a).mpr
      ⟨replayPrefix p a,ha,hq⟩

#print axioms prefix_replay_sound
#print axioms prefix_carrier
#print axioms prefix_suffix_replay
#print axioms prefix_assoc
#print axioms prefix_receipt_membership
end SignalY.AffineReceiptPrefix
