import AuditTernaryOrbitWitness
import AuditTernaryCount
namespace SignalY.Audit.TernaryRule
open SignalY.Recovery Tracework.RecursiveGrowth

structure OrbitRecord (n : Nat) where
  ruleIndex : Fin (3^(n*(n+1)))
  originIndex : Fin (3^n)
  transient : Nat
  period : Nat

def encodeOrbit {n : Nat} (w : OrbitWitness n) : OrbitRecord n :=
  ⟨ruleIndex n w.rule,spaceIndex n w.origin,w.transient,w.period⟩

noncomputable def decodeOrbit {n : Nat} (s : OrbitRecord n) : Option (OrbitWitness n) := by
  classical
  exact if h : canonicalSignature (indexRule n s.ruleIndex) (indexedSpace n s.originIndex) s.transient s.period then
    some ⟨indexRule n s.ruleIndex,indexedSpace n s.originIndex,s.transient,s.period,h⟩
  else none

theorem orbit_record_roundtrip {n : Nat} (w : OrbitWitness n) :
    decodeOrbit (encodeOrbit w)=some w := by
  classical
  unfold decodeOrbit encodeOrbit
  simp only
  split
  · rename_i h
    congr 1
    apply witness_identity
    · exact index_roundtrip n w.rule
    · exact indexed_roundtrip n w.origin
  · rename_i h
    exfalso
    apply h
    rw [index_roundtrip,indexed_roundtrip]
    exact w.canonical

#print axioms orbit_record_roundtrip
end SignalY.Audit.TernaryRule