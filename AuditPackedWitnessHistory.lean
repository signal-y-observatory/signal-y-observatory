import SignalY.NiemeierPackedBinding
open SignalY.Recovery SignalY.ThreeLatticeSequence SignalY.AffineProjection SignalY.AffineEuclideanRecovery
namespace SignalY.GlueAB
-- A: original indexed coefficient; B: projected word; R: retained witness.
def witnessFiber {m n : Nat} (p : GuardedHistory.Path m n)
    (s : Word m → Prop) (x : Word n) (w : Word m) : Prop :=
  s w ∧ GuardedHistory.move p w = x

theorem witness_union {m n : Nat} (p : GuardedHistory.Path m n)
    (s : Word m → Prop) (w : Word m) :
    (∃ x, GuardedHistory.exactMove p s x ∧ witnessFiber p s x w) ↔ s w := by
  constructor
  · rintro ⟨x, _, hw, _⟩
    exact hw
  · intro hw
    exact ⟨GuardedHistory.move p w, (GuardedHistory.recover p s _).mpr ⟨w, hw, rfl⟩, hw, rfl⟩

theorem packed_witness_history {m n : Nat} (p : GuardedHistory.Path m n)
    (cs : List Int) (encodePair : Nat → Int → Word m)
    (faithful : ∀ i j a b, encodePair i a = encodePair j b → i = j ∧ a = b)
    (s : LockedState Nat Int (coefficientRoot cs) m)
    (guard : ∀ w, s.carrier w ↔ ∃ i z, cs[i]? = some z ∧ encodePair i z = w)
    (i : Nat) (z : Int) :
    (∃ x, GuardedHistory.exactMove p s.carrier x ∧
      witnessFiber p s.carrier x (encodePair i z)) ↔
    (GuardedHistory.lockedMove p s).relation i z := by
  rw [witness_union, GuardedHistory.locked_history p s]
  change s.carrier (encodePair i z) ↔ cs[i]? = some z
  rw [guard]
  constructor
  · rintro ⟨j,b,h,e⟩
    obtain ⟨hj,hb⟩ := faithful j i b z e
    simpa [hj,hb] using h
  · intro h
    exact ⟨i,z,h,rfl⟩

theorem recovered_index_unique {cs : List Int} {i : Nat} {a b : Int}
    (ha : coefficientRoot cs i a) (hb : coefficientRoot cs i b) : a = b := by
  change cs[i]? = some a at ha
  change cs[i]? = some b at hb
  exact Option.some.inj (ha.symm.trans hb)
#print axioms witness_union
#print axioms packed_witness_history
#print axioms recovered_index_unique
end SignalY.GlueAB
