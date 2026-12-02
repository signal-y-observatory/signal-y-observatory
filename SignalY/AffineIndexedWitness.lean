import SignalY.AffineRetainedHistory

open SignalY.Recovery SignalY.RecursiveAffine SignalY.AffineProjection
open SignalY.ThreeLatticeSequence SignalY.AffineFiniteRecovery

namespace SignalY.AffineIndexedWitness

-- A residue parent may retain several witnesses; the full encoded word is the index.
def Bundle {A B : Type} {root : Tracework.Rel A B}
    {n k : Nat} (s : LockedState A B root (k+n))
    (parent : Word n) (index : Nat) : Prop :=
  ∃ w, s.carrier w ∧ truncate n k w = parent ∧ encode (k+n) w = index

def rebuild (n k : Nat) (index : Nat) : Word (k+n) :=
  decode (k+n) index

theorem record_member {A B : Type} {root : Tracework.Rel A B}
    {n k : Nat} (s : LockedState A B root (k+n))
    (w : Word (k+n)) (hw : s.carrier w) :
    Bundle s (truncate n k w) (encode (k+n) w) := by
  exact ⟨w, hw, rfl, rfl⟩

theorem rebuild_member {A B : Type} {root : Tracework.Rel A B}
    {n k : Nat} (s : LockedState A B root (k+n))
    (p : Word n) (i : Nat) (h : Bundle s p i) :
    s.carrier (rebuild n k i) ∧
    truncate n k (rebuild n k i) = p ∧
    encode (k+n) (rebuild n k i) = i := by
  obtain ⟨w, hw, hp, hi⟩ := h
  have hr : rebuild n k i = w := by
    unfold rebuild
    rw [← hi]
    exact recover (k+n) w
  rw [hr]
  exact ⟨hw, hp, hi⟩

theorem bundle_iff_rebuild {A B : Type} {root : Tracework.Rel A B}
    {n k : Nat} (s : LockedState A B root (k+n))
    (p : Word n) (i : Nat) :
    Bundle s p i ↔
    s.carrier (rebuild n k i) ∧
    truncate n k (rebuild n k i) = p ∧
    encode (k+n) (rebuild n k i) = i := by
  constructor
  · exact rebuild_member s p i
  · intro h
    exact ⟨rebuild n k i, h.1, h.2.1, h.2.2⟩

theorem indexed_roundtrip (n k : Nat) (w : Word (k+n)) :
    rebuild n k (encode (k+n) w) = w := by
  exact recover (k+n) w

theorem source_injective (n k : Nat) (a b : Word (k+n))
    (_hp : truncate n k a = truncate n k b)
    (hi : encode (k+n) a = encode (k+n) b) : a = b := by
  calc
    a = rebuild n k (encode (k+n) a) := (indexed_roundtrip n k a).symm
    _ = rebuild n k (encode (k+n) b) := congrArg (rebuild n k) hi
    _ = b := indexed_roundtrip n k b

theorem advanced_iff_bundle {A B : Type} {root : Tracework.Rel A B}
    {n k : Nat} (s : LockedState A B root (k+n))
    (hs : Closed s.carrier) (p : Word n) :
    (advance (n:=n) (k:=k) s).carrier p ↔
      ∃ i, Bundle s p i := by
  rw [step_membership_iff s hs p]
  constructor
  · rintro ⟨w, hw, hp⟩
    exact ⟨encode (k+n) w, w, hw, hp, rfl⟩
  · rintro ⟨i, w, hw, hp, hi⟩
    exact ⟨w, hw, hp⟩


theorem distinct_witnesses_distinct_indices (n k : Nat)
    (a b : Word (k+n))
    (hp : truncate n k a = truncate n k b) (hne : a ≠ b) :
    encode (k+n) a ≠ encode (k+n) b := by
  intro hi
  exact hne (source_injective n k a b hp hi)

#print axioms distinct_witnesses_distinct_indices
#print axioms record_member
#print axioms rebuild_member
#print axioms bundle_iff_rebuild
#print axioms indexed_roundtrip
#print axioms source_injective
#print axioms advanced_iff_bundle
end SignalY.AffineIndexedWitness
