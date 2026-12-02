import SignalY.NiemeierEndpointBinding
open SignalY.Recovery SignalY.ThreeLatticeSequence SignalY.AffineEuclideanRecovery
namespace SignalY.GlueAB
theorem bounded_endpoint_history {n : Nat} (p : GuardedHistory.Path 82 n)
    (cs : List Int)
    (bounds : ∀ i z, cs[i]? = some z → i < 2^64 ∧ -(2^63) ≤ z ∧ z < 2^63)
    (s : LockedState Nat Int (coefficientRoot cs) 82)
    (guard : ∀ w, s.carrier w ↔ ∃ i z, cs[i]? = some z ∧ endpointWord i z = w)
    (i : Nat) (z : Int) (hi : i < 2^64) (lo : -(2^63) ≤ z) (hz : z < 2^63) :
    (∃ x, GuardedHistory.exactMove p s.carrier x ∧
      witnessFiber p s.carrier x (endpointWord i z)) ↔
    (GuardedHistory.lockedMove p s).relation i z := by
  rw [witness_union, GuardedHistory.locked_history p s]
  change s.carrier (endpointWord i z) ↔ cs[i]? = some z
  rw [guard]
  constructor
  · rintro ⟨j,b,h,e⟩
    obtain ⟨hj,lb,hb⟩ := bounds j b h
    obtain ⟨eqi,eqz⟩ := endpoint_faithful j i b z hj hi lb hb lo hz e
    simpa [eqi,eqz] using h
  · intro h
    exact ⟨i,z,h,rfl⟩
#print axioms bounded_endpoint_history
end SignalY.GlueAB
