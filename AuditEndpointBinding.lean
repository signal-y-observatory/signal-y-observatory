import SignalY.NiemeierWitnessHistory
open SignalY.Recovery SignalY.AffineLockedLattice
namespace SignalY.GlueAB
def endpointCode (i : Nat) (z : Int) : Nat := i + 3^41 * signedCode z
def endpointWord (i : Nat) (z : Int) : Word 82 := decode 82 (endpointCode i z)
theorem signed64_capacity (z : Int) (lo : -(2^63) ≤ z) (hi : z < 2^63) :
    signedCode z < 2^64 := by
  unfold signedCode
  split <;> omega
theorem endpoint_bound (i : Nat) (z : Int) (hi : i < 2^64)
    (lo : -(2^63) ≤ z) (hz : z < 2^63) :
    endpointCode i z < 3^82 := by
  have h := signed64_capacity z lo hz
  unfold endpointCode
  omega
theorem endpoint_roundtrip (i : Nat) (z : Int) (hi : i < 2^64)
    (lo : -(2^63) ≤ z) (hz : z < 2^63) :
    (encode 82 (endpointWord i z)) % 3^41 = i ∧
    (encode 82 (endpointWord i z)) / 3^41 = signedCode z := by
  unfold endpointWord
  rw [reconstruct _ _ (endpoint_bound i z hi lo hz)]
  unfold endpointCode
  constructor <;> omega
theorem endpoint_faithful (i j : Nat) (a b : Int)
    (hi : i < 2^64) (hj : j < 2^64)
    (la : -(2^63) ≤ a) (ha : a < 2^63)
    (lb : -(2^63) ≤ b) (hb : b < 2^63)
    (h : endpointWord i a = endpointWord j b) : i = j ∧ a = b := by
  have x := endpoint_roundtrip i a hi la ha
  have y := endpoint_roundtrip j b hj lb hb
  rw [h] at x
  exact ⟨x.1.symm.trans y.1, signedCode_injective _ _ (x.2.symm.trans y.2)⟩
#print axioms signed64_capacity
#print axioms endpoint_bound
#print axioms endpoint_roundtrip
#print axioms endpoint_faithful
end SignalY.GlueAB
