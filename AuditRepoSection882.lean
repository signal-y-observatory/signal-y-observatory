import SignalY.AffineLockedLattice
namespace SignalY.ExtensionIntervalAudit
-- Gram determinant scales by the square of the extension index.
-- Recover the four-carrier identity from the existing common base.
theorem determinant_consistency (D d1 d2 dj dm i1 i2 ij im : Nat)
    (hD1 : d1 * (i1*i1) = D)
    (hD2 : d2 * (i2*i2) = D)
    (hDj : dj * (ij*ij) = D)
    (hDm : dm * (im*im) = D)
    (hindex : ij*im = i1*i2)
    (hi1 : 0 < i1) (hi2 : 0 < i2) :
    dj*dm = d1*d2 := by
  have h : (dj*dm)*((ij*im)*(ij*im)) = (d1*d2)*((i1*i2)*(i1*i2)) := by
    calc
      _ = (dj*(ij*ij))*(dm*(im*im)) := by ac_rfl
      _ = D*D := by rw [hDj,hDm]
      _ = (d1*(i1*i1))*(d2*(i2*i2)) := by rw [hD1,hD2]
      _ = _ := by ac_rfl
  rw [hindex] at h
  exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.mul_pos hi1 hi2) (Nat.mul_pos hi1 hi2)) h

theorem binary_index_consistency (a b j m : Nat) (h : j+m=a+b) :
    2^j * 2^m = 2^a * 2^b := by
  rw [← Nat.pow_add, ← Nat.pow_add, h]
#print axioms determinant_consistency
#print axioms binary_index_consistency
end SignalY.ExtensionIntervalAudit