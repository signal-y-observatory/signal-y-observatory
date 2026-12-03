import AuditTernaryTranslationSum
namespace SignalY.Audit.TernaryRule
open SignalY.Recovery Tracework.RecursiveGrowth

structure DigitOrbitRecord (n : Nat) where
  parameters : Word (n*(n+1))
  origin : Word n
  transient : Nat
  period : Nat

def digitToIndex {n : Nat} (d : DigitOrbitRecord n) : OrbitRecord n :=
  ⟨⟨encode _ d.parameters,bounded _ _⟩,
   ⟨encode _ d.origin,bounded _ _⟩,d.transient,d.period⟩

def indexToDigit {n : Nat} (s : OrbitRecord n) : DigitOrbitRecord n :=
  ⟨decode _ s.ruleIndex.val,decode _ s.originIndex.val,s.transient,s.period⟩

theorem digit_roundtrip {n : Nat} (d : DigitOrbitRecord n) :
    indexToDigit (digitToIndex d)=d := by
  cases d
  simp [indexToDigit,digitToIndex,recover]

theorem index_digit_roundtrip {n : Nat} (s : OrbitRecord n) :
    digitToIndex (indexToDigit s)=s := by
  cases s with
  | mk r a m l =>
    have hr : (⟨encode _ (decode _ r.val),bounded _ _⟩ : Fin (3^(n*(n+1))))=r :=
      Fin.ext (reconstruct _ _ r.isLt)
    have ha : (⟨encode _ (decode _ a.val),bounded _ _⟩ : Fin (3^n))=a :=
      Fin.ext (reconstruct _ _ a.isLt)
    change OrbitRecord.mk _ _ m l = OrbitRecord.mk r a m l
    simp only [indexToDigit]
    rw [hr,ha]

def encodeDigitOrbit {n : Nat} (w : OrbitWitness n) : DigitOrbitRecord n :=
  ⟨pack n w.rule,word n w.origin,w.transient,w.period⟩

theorem digit_encode_compatible {n : Nat} (w : OrbitWitness n) :
    digitToIndex (encodeDigitOrbit w)=encodeOrbit w := rfl

noncomputable def decodeDigitOrbit {n : Nat} (d : DigitOrbitRecord n) :
    Option (OrbitWitness n) := decodeOrbit (digitToIndex d)

theorem digit_orbit_recover {n : Nat} (w : OrbitWitness n) :
    decodeDigitOrbit (encodeDigitOrbit w)=some w := by
  rw [decodeDigitOrbit,digit_encode_compatible,orbit_record_roundtrip]

theorem digit_orbit_exact {n : Nat} (d : DigitOrbitRecord n) (w : OrbitWitness n) :
    decodeDigitOrbit d=some w ↔ encodeDigitOrbit w=d := by
  rw [decodeDigitOrbit,orbit_decode_exact,← digit_encode_compatible]
  constructor
  · intro h
    have e := congrArg (@indexToDigit n) h
    simpa only [digit_roundtrip] using e
  · intro h
    exact congrArg (@digitToIndex n) h

#print axioms digit_roundtrip
#print axioms index_digit_roundtrip
#print axioms digit_orbit_exact
end SignalY.Audit.TernaryRule