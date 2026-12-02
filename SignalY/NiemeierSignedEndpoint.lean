import SignalY.NiemeierBoundedHistory
open SignalY.AffineLockedLattice SignalY.Recovery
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
theorem endpoint_valid_image (w : Word 82) :
    (∃ i z, i < 2^64 ∧ -(2^63) ≤ z ∧ z < 2^63 ∧ endpointWord i z = w) ↔
    (encode 82 w) % 3^41 < 2^64 ∧ (encode 82 w) / 3^41 < 2^64 := by
  constructor
  · rintro ⟨i,z,hi,lo,hz,rfl⟩
    obtain ⟨h1,h2⟩ := endpoint_roundtrip i z hi lo hz
    rw [h1,h2]
    exact ⟨hi,signed64_capacity z lo hz⟩
  · rintro ⟨hi,hc⟩
    let i := encode 82 w % 3^41
    let c := encode 82 w / 3^41
    obtain ⟨lo,hz⟩ := signed_decode_bound c hc
    refine ⟨i,signedDecode c,hi,lo,hz,?_⟩
    unfold endpointWord endpointCode
    rw [signed_encode_decode]
    have h : i + 3^41 * c = encode 82 w := by
      dsimp [i,c]
      omega
    rw [h, recover]
#print axioms endpoint_valid_image
end SignalY.GlueAB
