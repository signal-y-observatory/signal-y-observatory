import SignalY.NiemeierBoundedHistory
open SignalY.AffineLockedLattice
namespace SignalY.GlueAB
def signedDecode (c : Nat) : Int :=
  if c % 2 = 0 then (c / 2 : Nat) else -((c / 2 : Nat) : Int) - 1

theorem signed_decode_encode (z : Int) : signedDecode (signedCode z) = z := by
  unfold signedDecode signedCode
  split <;> split <;> omega

theorem signed_decode_bound (c : Nat) (h : c < 2^64) :
    -(2^63) ≤ signedDecode c ∧ signedDecode c < 2^63 := by
  unfold signedDecode
  split <;> omega

theorem signed_encode_decode (c : Nat) : signedCode (signedDecode c) = c := by
  unfold signedDecode signedCode
  split <;> split <;> omega

open SignalY.Recovery in
theorem endpoint_signed_roundtrip (i : Nat) (z : Int) (hi : i < 2^64)
    (lo : -(2^63) ≤ z) (hz : z < 2^63) :
    ((encode 82 (endpointWord i z)) % 3^41,
      signedDecode ((encode 82 (endpointWord i z)) / 3^41)) = (i,z) := by
  obtain ⟨h1,h2⟩ := endpoint_roundtrip i z hi lo hz
  rw [h1,h2,signed_decode_encode]
#print axioms signed_decode_encode
#print axioms signed_decode_bound
#print axioms signed_encode_decode
#print axioms endpoint_signed_roundtrip
end SignalY.GlueAB
