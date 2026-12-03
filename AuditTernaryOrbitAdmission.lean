import AuditTernaryOrbitRecord
namespace SignalY.Audit.TernaryRule
open Tracework.RecursiveGrowth

theorem orbit_decode_sound {n : Nat} (s : OrbitRecord n) (w : OrbitWitness n)
    (h : decodeOrbit s = some w) : encodeOrbit w = s := by
  unfold decodeOrbit at h
  split at h
  · rename_i hc
    have e := Option.some.inj h
    rw [← e]
    cases s with
    | mk ri oi m l =>
      change OrbitRecord.mk (ruleIndex n (indexRule n ri))
        (spaceIndex n (indexedSpace n oi)) m l = OrbitRecord.mk ri oi m l
      rw [rule_roundtrip,space_roundtrip]
  · contradiction

theorem orbit_decode_exact {n : Nat} (s : OrbitRecord n) (w : OrbitWitness n) :
    decodeOrbit s = some w ↔ encodeOrbit w = s := by
  constructor
  · exact orbit_decode_sound s w
  · intro h
    rw [← h,orbit_record_roundtrip]

theorem orbit_decode_admitted {n : Nat} (s : OrbitRecord n) :
    (∃ w, decodeOrbit s = some w) ↔
      canonicalSignature (indexRule n s.ruleIndex) (indexedSpace n s.originIndex)
        s.transient s.period := by
  unfold decodeOrbit
  split
  · rename_i hc
    exact ⟨fun _ => hc,fun _ => ⟨_,rfl⟩⟩
  · rename_i hc
    constructor
    · rintro ⟨w,h⟩
      contradiction
    · intro h
      exact False.elim (hc h)

theorem orbit_decode_reject {n : Nat} (s : OrbitRecord n) :
    decodeOrbit s = none ↔
      ¬ canonicalSignature (indexRule n s.ruleIndex) (indexedSpace n s.originIndex)
        s.transient s.period := by
  unfold decodeOrbit
  split
  · rename_i hc
    constructor
    · intro h
      contradiction
    · intro h
      exact False.elim (h hc)
  · rename_i hc
    exact ⟨fun _ => hc,fun _ => rfl⟩

theorem orbit_encode_injective {n : Nat} :
    Function.Injective (@encodeOrbit n) := by
  intro w z e
  have h := congrArg (@decodeOrbit n) e
  rw [orbit_record_roundtrip,orbit_record_roundtrip] at h
  exact Option.some.inj h

#print axioms orbit_decode_sound
#print axioms orbit_decode_exact
#print axioms orbit_decode_admitted
#print axioms orbit_decode_reject
#print axioms orbit_encode_injective
end SignalY.Audit.TernaryRule