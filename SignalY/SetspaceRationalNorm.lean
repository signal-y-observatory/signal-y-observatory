import SignalY.SetspaceUnitNorm
import Init.Data.Rat.Lemmas
namespace SignalY.SetspaceRationalNorm
theorem below_unit (x : Rat) (hx : 0 ≤ x) (hu : x < 1) (k : Nat) :
    x^(k+1) < 1 := by
  induction k with
  | zero => simpa using hu
  | succ k ih =>
    rw [Rat.pow_succ]
    have hp : 0 ≤ x^(k+1) := Rat.pow_nonneg hx
    have hle := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt hu) hp
    rw [Rat.mul_one] at hle
    exact (Rat.lt_iff_le_and_not_ge).2 ⟨Rat.le_trans hle (Rat.le_of_lt ih), fun hh => (Rat.lt_iff_le_and_not_ge.mp ih).2 (Rat.le_trans hh hle)⟩
theorem above_unit (x : Rat) (hx : 1 < x) (k : Nat) :
    1 < x^(k+1) := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [Rat.pow_succ]
    have hp : 0 ≤ x^(k+1) := Rat.le_of_lt ((Rat.lt_iff_le_and_not_ge).2 ⟨Rat.le_trans (by decide : (0:Rat) ≤ 1) (Rat.le_of_lt ih), fun hh => (Rat.lt_iff_le_and_not_ge.mp ih).2 (Rat.le_trans hh (by decide : (0:Rat) ≤ 1))⟩)
    have hle := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt hx) hp
    rw [Rat.mul_one] at hle
    exact (Rat.lt_iff_le_and_not_ge).2 ⟨Rat.le_trans (Rat.le_of_lt ih) hle, fun hh => (Rat.lt_iff_le_and_not_ge.mp ih).2 (Rat.le_trans hle hh)⟩
theorem unit_power (x : Rat) (hx : 0 ≤ x) (k : Nat) (hk : 0 < k)
    (he : x^k = 1) : x=1 := by
  cases k with
  | zero => omega
  | succ k =>
    apply Rat.le_antisymm
    · apply Classical.byContradiction; intro h
      have hh := above_unit x ((Classical.not_not.mp (fun hn => h (Rat.not_lt.mp hn)))) k
      rw [he] at hh
      exact (Rat.lt_irrefl) hh
    · apply Classical.byContradiction; intro h
      have hh := below_unit x hx ((Classical.not_not.mp (fun hn => h (Rat.not_lt.mp hn)))) k
      rw [he] at hh
      exact (Rat.lt_irrefl) hh
#print axioms below_unit
#print axioms above_unit
#print axioms unit_power
end SignalY.SetspaceRationalNorm
