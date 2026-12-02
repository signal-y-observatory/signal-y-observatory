import SignalY.FastWidth
namespace SignalY.FastWidthProof
open SignalY.FastWidth SignalY.CarrierCompression SignalY.MinimalCarrier
 theorem optimal (m z : Nat) (h : z < 3^m) : width z <= m := by
  induction m generalizing z with
  | zero =>
    have hz : z = 0 := by simp at h; omega
    subst z
    rw [width]
    simp
  | succ m ih =>
    rw [width]
    split
    · omega
    · rw [Nat.pow_succ] at h
      have hd : z/3 < 3^m := by omega
      have hh := ih (z/3) hd
      omega
 theorem equivalent (z : Nat) : width z = minimalWidth z := Nat.le_antisymm (optimal _ _ (compressed_bound z)) (minimal _ _ (sufficient z))
end SignalY.FastWidthProof