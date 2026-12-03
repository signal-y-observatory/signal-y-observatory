import SignalY.NiemeierSignedEndpoint
open SignalY.Recovery SignalY.AffineLockedLattice
namespace SignalY.GlueAB
def checkedEndpointDecode (w : Word 82) : Option (Nat × Int) :=
  let i := encode 82 w % 3^41
  let c := encode 82 w / 3^41
  if i < 2^64 ∧ c < 2^64 then some (i,signedDecode c) else none

set_option maxHeartbeats 200000 in
set_option maxRecDepth 4096 in
theorem checked_endpoint_spec (w : Word 82) (i : Nat) (z : Int) :
    checkedEndpointDecode w = some (i,z) ↔
    i < 2^64 ∧ -(2^63) ≤ z ∧ z < 2^63 ∧ endpointWord i z = w := by
  generalize he : encode 82 w = r
  have valid := endpoint_valid_image w
  rw [he] at valid
  have hd : checkedEndpointDecode w =
      (if r % 3^41 < 2^64 ∧ r / 3^41 < 2^64 then
        some (r % 3^41, signedDecode (r / 3^41)) else none) := by
    unfold checkedEndpointDecode
    rw [he]
  rw [hd]
  constructor
  · intro h
    split at h
    next hv =>
      obtain ⟨a,b,ha,lb,hb,hw⟩ := valid.mpr hv
      have hr := endpoint_signed_roundtrip a b ha lb hb
      rw [hw,he] at hr
      have eq := (Option.some.inj h).symm.trans hr
      have ei : i = a := congrArg Prod.fst eq
      have ez : z = b := congrArg Prod.snd eq
      subst i
      subst z
      exact ⟨ha,lb,hb,hw⟩
    next =>
      have hf : False := by
        have hn : (none : Option (Nat × Int)) ≠ some (i,z) := by simp
        exact hn h
      exact hf.elim
  · rintro ⟨hi,lo,hz,hw⟩
    have hr := endpoint_signed_roundtrip i z hi lo hz
    have hv := valid.mp ⟨i,z,hi,lo,hz,hw⟩
    rw [hw,he] at hr
    rw [if_pos hv,hr]
#print axioms checked_endpoint_spec
end SignalY.GlueAB
