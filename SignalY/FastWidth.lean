import SignalY.CompressionContinuity
namespace SignalY.FastWidth
open SignalY.CarrierCompression SignalY.MinimalCarrier
 def width (z : Nat) : Nat := if z = 0 then 0 else 1 + width (z / 3)
 termination_by z
 decreasing_by omega
 theorem sufficient (z : Nat) : z < 3^(width z) := by
  induction z using Nat.strongRecOn with
  | ind z ih =>
    rw [width]
    split
    · omega
    · have h := ih (z/3) (by omega)
      rw [Nat.add_comm 1, Nat.pow_succ]
      omega
end SignalY.FastWidth