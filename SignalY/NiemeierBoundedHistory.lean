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
theorem bounded_history_reconstruction {n k : Nat}
    (p : GuardedHistory.Path 82 n) (q : GuardedHistory.Path 82 k)
    (cs ds : List Int)
    (bc : ∀ i z, cs[i]? = some z → i < 2^64 ∧ -(2^63) ≤ z ∧ z < 2^63)
    (bd : ∀ i z, ds[i]? = some z → i < 2^64 ∧ -(2^63) ≤ z ∧ z < 2^63)
    (s : LockedState Nat Int (coefficientRoot cs) 82)
    (t : LockedState Nat Int (coefficientRoot ds) 82)
    (gs : ∀ w, s.carrier w ↔ ∃ i z, cs[i]? = some z ∧ endpointWord i z = w)
    (gt : ∀ w, t.carrier w ↔ ∃ i z, ds[i]? = some z ∧ endpointWord i z = w)
    (obs : ∀ w : Word 82,
      (∃ x, GuardedHistory.exactMove p s.carrier x ∧ witnessFiber p s.carrier x w) ↔
      (∃ y, GuardedHistory.exactMove q t.carrier y ∧ witnessFiber q t.carrier y w)) :
    cs = ds := by
  have recover : ∀ i z, i < 2^64 → -(2^63) ≤ z → z < 2^63 →
      (cs[i]? = some z ↔ ds[i]? = some z) := by
    intro i z hi lo hz
    have h1 := bounded_endpoint_history p cs bc s gs i z hi lo hz
    have h2 := bounded_endpoint_history q ds bd t gt i z hi lo hz
    rw [GuardedHistory.locked_history p s] at h1
    rw [GuardedHistory.locked_history q t] at h2
    exact h1.symm.trans ((obs (endpointWord i z)).trans h2)
  apply List.ext_getElem?
  intro i
  cases hc : cs[i]? with
  | none =>
    cases hd : ds[i]? with
    | none => rfl
    | some z =>
      obtain ⟨hi,lo,hz⟩ := bd i z hd
      have h := (recover i z hi lo hz).mpr hd
      rw [hc] at h
      contradiction
  | some z =>
    obtain ⟨hi,lo,hz⟩ := bc i z hc
    exact ((recover i z hi lo hz).mp hc).symm
#print axioms bounded_history_reconstruction
end SignalY.GlueAB
