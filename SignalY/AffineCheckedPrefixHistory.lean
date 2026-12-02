import SignalY.AffineReceiptPrefix

open SignalY.Recovery SignalY.RecursiveAffine SignalY.AffineProjection
open SignalY.ThreeLatticeSequence

namespace SignalY.AffineCheckedPrefixHistory
open GuardedHistory SignalY.AffinePathWitness SignalY.AffinePathComposition
open SignalY.AffineReceiptLedger SignalY.AffineReceiptPrefix

-- Each entry preserves the typed prefix and the claimed intermediate parent.
abbrev PrefixPath (m : Nat) := (n : Nat) × Path m n
abbrev PrefixEntry (m : Nat) := (n : Nat) × Path m n × Word n

def replayEntry {m : Nat} (a : Nat) (t : PrefixPath m) : PrefixEntry m :=
  ⟨t.1, t.2, replayPrefix t.2 a⟩

def EntryValid {m : Nat} (a : Nat) (entry : PrefixEntry m) : Prop :=
  entry.2.2 = replayPrefix entry.2.1 a

def HistoryValid {m : Nat} (a : Nat) (entries : List (PrefixEntry m)) : Prop :=
  ∀ entry, entry ∈ entries → EntryValid a entry

def replayHistory {m : Nat} (a : Nat) (paths : List (PrefixPath m)) :
    List (PrefixEntry m) := paths.map (replayEntry a)

theorem replayEntry_valid {m : Nat} (a : Nat) (p : PrefixPath m) :
    EntryValid a (replayEntry a p) := by
  rfl

theorem replayHistory_valid {m : Nat} (a : Nat) (paths : List (PrefixPath m)) :
    HistoryValid a (replayHistory a paths) := by
  intro entry he
  obtain ⟨path,hpath,heq⟩ := List.mem_map.mp he
  rw [← heq]
  exact replayEntry_valid a path

theorem entry_mismatch_rejected {m : Nat} (a : Nat)
    (entries : List (PrefixEntry m)) (entry : PrefixEntry m)
    (he : entry ∈ entries) (hm : entry.2.2 ≠ replayPrefix entry.2.1 a) :
    ¬ HistoryValid a entries := by
  intro h
  exact hm (h entry he)

theorem replayHistory_length {m : Nat} (a : Nat) (paths : List (PrefixPath m)) :
    (replayHistory a paths).length = paths.length := by
  simp [replayHistory]

theorem replayHistory_append {m : Nat} (a : Nat)
    (left right : List (PrefixPath m)) :
    replayHistory a (left ++ right) =
      replayHistory a left ++ replayHistory a right := by
  simp [replayHistory, List.map_append]

theorem valid_append_iff {m : Nat} (a : Nat)
    (left right : List (PrefixEntry m)) :
    HistoryValid a (left ++ right) ↔
      HistoryValid a left ∧ HistoryValid a right := by
  simp only [HistoryValid, List.mem_append]
  constructor
  · intro h
    constructor
    · intro entry he; exact h entry (Or.inl he)
    · intro entry he; exact h entry (Or.inr he)
  · rintro ⟨hl,hr⟩ entry he
    rcases he with he | he
    · exact hl entry he
    · exact hr entry he

theorem final_receipt_checked_history {A B : Type} {root : Tracework.Rel A B}
    {m l : Nat} (full : Path m l) (s : LockedState A B root m)
    (x : Word l) (a : Nat) (ha : a ∈ receipts full s x)
    (paths : List (PrefixPath m)) :
    HistoryValid a (replayHistory a paths) ∧
    s.carrier (decode m a) ∧
    move full (decode m a) = x ∧
    (lockedMove full s).relation = root := by
  obtain ⟨hw,hx,_⟩ := replay_sound full s x a ha
  exact ⟨replayHistory_valid a paths,hw,hx,GuardedHistory.locked_history full s⟩


-- A checked prefix must admit a suffix reproducing the retained final path.
def IsPrefix {m l : Nat} (full : Path m l) (t : PrefixPath m) : Prop :=
  ∃ suffix : Path t.1 l, append t.2 suffix = full

def AllPrefixes {m l : Nat} (full : Path m l)
    (paths : List (PrefixPath m)) : Prop :=
  ∀ t, t ∈ paths → IsPrefix full t

theorem checked_prefix_reaches_final {A B : Type} {root : Tracework.Rel A B}
    {m n l : Nat} (full : Path m l) (pref : Path m n)
    (s : LockedState A B root m) (x : Word l) (a : Nat)
    (ha : a ∈ receipts full s x) (hp : IsPrefix full ⟨n,pref⟩) :
    ∃ suffix : Path n l,
      move suffix (replayPrefix pref a) = x ∧
      (lockedMove pref s).relation = root := by
  obtain ⟨suffix,he⟩ := hp
  have hx := (replay_sound full s x a ha).2.1
  rw [← he, move_append] at hx
  exact ⟨suffix,hx,GuardedHistory.locked_history pref s⟩

theorem checked_prefix_history_all {A B : Type} {root : Tracework.Rel A B}
    {m l : Nat} (full : Path m l) (s : LockedState A B root m)
    (x : Word l) (a : Nat) (ha : a ∈ receipts full s x)
    (paths : List (PrefixPath m)) (hpaths : AllPrefixes full paths) :
    HistoryValid a (replayHistory a paths) ∧
    (∀ t, t ∈ paths →
      ∃ suffix : Path t.1 l,
        move suffix (replayPrefix t.2 a) = x ∧
        (lockedMove t.2 s).relation = root) := by
  constructor
  · exact replayHistory_valid a paths
  · intro t ht
    exact checked_prefix_reaches_final full t.2 s x a ha (hpaths t ht)

#print axioms checked_prefix_reaches_final
#print axioms checked_prefix_history_all
#print axioms replayEntry_valid
#print axioms replayHistory_valid
#print axioms entry_mismatch_rejected
#print axioms replayHistory_length
#print axioms replayHistory_append
#print axioms valid_append_iff
#print axioms final_receipt_checked_history
end SignalY.AffineCheckedPrefixHistory
