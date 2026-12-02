import SignalY.SetspaceNorm
namespace SignalY.SetspaceUnitNorm
open SignalY.SetspaceNorm SignalY.AffineHermitian
theorem nonnegative (a : Gaussian) : 0 ≤ sqnorm a := by
  rw [energy_bridge]
  exact positive a
theorem nat_unit_power (m k : Nat) (hk : 0 < k) (h : m^k = 1) : m = 1 := by
  cases k with
  | zero => omega
  | succ k =>
    rw [Nat.pow_succ] at h
    have hd : m ∣ 1 := ⟨m^k, by rw [Nat.mul_comm]; exact h.symm⟩
    exact Nat.eq_one_of_dvd_one hd
theorem int_unit_power (m : Int) (hm : 0 ≤ m) (k : Nat) (hk : 0 < k)
    (h : m^k = 1) : m = 1 := by
  have he : (Int.ofNat m.toNat : Int) = m := Int.toNat_of_nonneg hm
  have hn : m.toNat ^ k = 1 := by
    have hh := congrArg Int.toNat h
    rw [Int.toNat_pow_of_nonneg hm k] at hh
    exact hh
  have hu := nat_unit_power m.toNat k hk hn
  omega
theorem root_unit (a : Gaussian) (k : Nat) (hk : 0 < k)
    (h : pow a k = (1,0)) : sqnorm a = 1 := by
  have hn := norm_pow a k
  rw [h] at hn
  have he : sqnorm (1,0) = 1 := by decide
  rw [he] at hn
  exact int_unit_power (sqnorm a) (nonnegative a) k hk hn.symm
#print axioms nonnegative
#print axioms nat_unit_power
#print axioms int_unit_power
#print axioms root_unit
end SignalY.SetspaceUnitNorm
