import SignalY.AffineCheckedPrefixHistory

open SignalY.Recovery SignalY.RecursiveAffine SignalY.AffineProjection
open SignalY.ThreeLatticeSequence

namespace SignalY.AffineReceiptChainIntegrity
open GuardedHistory SignalY.AffinePathWitness SignalY.AffinePathComposition
open SignalY.AffineReceiptLedger SignalY.AffineReceiptPrefix
open SignalY.AffineCheckedPrefixHistory

-- Canonical prefix schedule includes the starting state and each successive state.
def prefixSchedule {m n : Nat} : Path m n → List (PrefixPath m)
  | .nil _ => [⟨m, Path.nil m⟩]
  | .step k prev => prefixSchedule prev ++ [⟨_, Path.step k prev⟩]

-- Unlike pointwise history validity, equality to the canonical schedule
-- detects deletion and reordering as well as wrong intermediate parents.
def ChainValid {m n : Nat} (a : Nat) (full : Path m n)
    (entries : List (PrefixEntry m)) : Prop :=
  entries = replayHistory a (prefixSchedule full)

def canonicalChain {m n : Nat} (a : Nat) (full : Path m n) :
    List (PrefixEntry m) := replayHistory a (prefixSchedule full)

theorem canonical_valid {m n : Nat} (a : Nat) (full : Path m n) :
    ChainValid a full (canonicalChain a full) := by
  rfl

theorem chain_is_history_valid {m n : Nat} (a : Nat) (full : Path m n)
    (entries : List (PrefixEntry m)) (h : ChainValid a full entries) :
    HistoryValid a entries := by
  rw [h]
  exact replayHistory_valid a (prefixSchedule full)

theorem different_chain_rejected {m n : Nat} (a : Nat) (full : Path m n)
    (entries : List (PrefixEntry m))
    (h : entries ≠ canonicalChain a full) : ¬ ChainValid a full entries := by
  exact h

theorem deletion_rejected {m n : Nat} (a : Nat) (full : Path m n)
    (entries : List (PrefixEntry m))
    (hlen : entries.length < (canonicalChain a full).length) :
    ¬ ChainValid a full entries := by
  intro h
  have he : entries.length = (canonicalChain a full).length := congrArg List.length h
  omega

theorem reorder_rejected {m n : Nat} (a : Nat) (full : Path m n)
    (entries : List (PrefixEntry m))
    (h : entries ≠ canonicalChain a full) : ¬ ChainValid a full entries := by
  exact different_chain_rejected a full entries h

theorem altered_entry_rejected {m n : Nat} (a : Nat) (full : Path m n)
    (entries : List (PrefixEntry m)) (entry : PrefixEntry m)
    (he : entry ∈ entries) (hm : entry.2.2 ≠ replayPrefix entry.2.1 a) :
    ¬ ChainValid a full entries := by
  intro h
  exact entry_mismatch_rejected a entries entry he hm (chain_is_history_valid a full entries h)

-- Each step appends exactly one receipt entry in the correct order.
theorem canonical_step {m n k : Nat} (a : Nat) (prev : Path m (k+n)) :
    canonicalChain a (Path.step k prev) =
    canonicalChain a prev ++ [replayEntry a ⟨n,Path.step k prev⟩] := by
  simp [canonicalChain, prefixSchedule, replayHistory, List.map_append]

theorem chain_length {m n : Nat} (a : Nat) (full : Path m n)
    (entries : List (PrefixEntry m)) (h : ChainValid a full entries) :
    entries.length = (prefixSchedule full).length := by
  rw [h]
  exact replayHistory_length a (prefixSchedule full)


def stepCount {m n : Nat} : Path m n → Nat
  | .nil _ => 0
  | .step _ prev => stepCount prev + 1

theorem schedule_length {m n : Nat} (full : Path m n) :
    (prefixSchedule full).length = stepCount full + 1 := by
  induction full with
  | nil => rfl
  | step k prev ih =>
      simp [prefixSchedule, stepCount, List.length_append, ih]

theorem schedule_all_prefixes {m n : Nat} (full : Path m n) :
    AllPrefixes full (prefixSchedule full) := by
  induction full with
  | nil =>
      intro t ht
      simp only [prefixSchedule, List.mem_cons, List.not_mem_nil, or_false] at ht
      subst t
      exact ⟨Path.nil m, rfl⟩
  | step k prev ih =>
      intro t ht
      simp only [prefixSchedule, List.mem_append, List.mem_singleton] at ht
      rcases ht with hprev | hlast
      · obtain ⟨suffix, hsuf⟩ := ih t hprev
        refine ⟨append suffix (Path.step k (Path.nil _)), ?_⟩
        rw [← SignalY.AffinePathAssociativity.append_assoc, hsuf]
        rfl
      · cases hlast
        exact ⟨Path.nil _, rfl⟩

theorem canonical_chain_reaches_final {A B : Type} {root : Tracework.Rel A B}
    {m n : Nat} (full : Path m n) (s : LockedState A B root m)
    (x : Word n) (a : Nat) (ha : a ∈ receipts full s x) :
    HistoryValid a (canonicalChain a full) ∧
    (∀ t, t ∈ prefixSchedule full →
      ∃ suffix : Path t.1 n,
        move suffix (replayPrefix t.2 a) = x ∧
        (lockedMove t.2 s).relation = root) := by
  exact checked_prefix_history_all full s x a ha
    (prefixSchedule full) (schedule_all_prefixes full)

#print axioms schedule_length
#print axioms schedule_all_prefixes
#print axioms canonical_chain_reaches_final
#print axioms canonical_valid
#print axioms chain_is_history_valid
#print axioms different_chain_rejected
#print axioms deletion_rejected
#print axioms reorder_rejected
#print axioms altered_entry_rejected
#print axioms canonical_step
#print axioms chain_length
end SignalY.AffineReceiptChainIntegrity
