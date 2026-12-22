import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Fixed numerical comparisons for the scale audit. These compare already
established power envelopes; they do not prove the source structure theorem. -/

namespace PaperScaleMargins

private theorem monotone_power {u : ℝ} (hu : 1 ≤ u) {a b : ℤ} (hab : a ≤ b) :
    u ^ a ≤ u ^ b :=
  zpow_le_zpow_right₀ hu hab

private theorem absorb {u c : ℝ} {a b k : ℤ} (hu : 1 ≤ u)
    (hc : c ≤ u ^ k) (hk : k + a ≤ b) : c * u ^ a ≤ u ^ b := by
  have hu₀ : 0 < u := by linarith
  calc
    _ ≤ u ^ k * u ^ a := mul_le_mul_of_nonneg_right hc (zpow_nonneg hu₀.le _)
    _ = u ^ (k + a) := (zpow_add₀ hu₀.ne' _ _).symm
    _ ≤ _ := monotone_power hu hk

/-- Here N = u^288 and the comparison scale t = u^48. The rows are,
respectively, room after projection and deletion, half-density ceiling,
codimension room, lower energy, strict energy denominator, lower payoff
margin, pointwise upper cap, and the self-pair cap after dividing by M. -/
theorem finite_margins {u : ℝ} (hu : 200 ≤ u) :
    (20 * u ^ (573 : ℤ) + u ^ (2 : ℤ) + 10 * u ^ (531 : ℤ) ≤ u ^ (575 : ℤ)) ∧
    (4 * u ^ (-287 : ℤ) ≤ 1) ∧
    (4 * u ^ (192 : ℤ) ≤ u ^ (288 : ℤ)) ∧
    (168 * u ^ (-100 : ℤ) ≤ u ^ (-99 : ℤ)) ∧
    (2 * u ^ (-100 : ℤ) < 10 * u ^ (-96 : ℤ)) ∧
    (u ^ (-432 : ℤ) ≤ u ^ (-393 : ℤ)) ∧
    (6724 * u ^ (-847 : ℤ) ≤ u ^ (-816 : ℤ)) ∧
    (328 * u ^ (-1151 : ℤ) ≤ u ^ (-960 : ℤ)) := by
  have h1 : 1 ≤ u := by linarith
  have h0 : 0 < u := by linarith
  have h2 : (40000 : ℝ) ≤ u ^ (2 : ℤ) := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 200) hu 2
    norm_num at h ⊢
    exact h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have ha := monotone_power h1 (show (2 : ℤ) ≤ 573 by norm_num)
    have hb := monotone_power h1 (show (531 : ℤ) ≤ 573 by norm_num)
    calc
      _ ≤ 31 * u ^ (573 : ℤ) := by linarith only [ha, hb]
      _ ≤ _ := absorb h1 ((by norm_num : (31 : ℝ) ≤ 40000).trans h2) (by norm_num)
  · have h := absorb (a := -287) (b := 0) h1
      ((by norm_num : (4 : ℝ) ≤ 40000).trans h2) (by norm_num)
    simpa only [zpow_zero] using h
  · exact absorb h1 ((by norm_num : (4 : ℝ) ≤ 40000).trans h2) (by norm_num)
  · exact absorb (k := 1) h1 (by simpa using (by linarith : (168 : ℝ) ≤ u)) (by norm_num)
  · calc
      _ < 10 * u ^ (-100 : ℤ) := mul_lt_mul_of_pos_right (by norm_num) (zpow_pos h0 _)
      _ ≤ _ := mul_le_mul_of_nonneg_left (monotone_power h1 (by norm_num)) (by norm_num)
  · exact monotone_power h1 (by norm_num)
  · exact absorb h1 ((by norm_num : (6724 : ℝ) ≤ 40000).trans h2) (by norm_num)
  · exact absorb h1 ((by norm_num : (328 : ℝ) ≤ 40000).trans h2) (by norm_num)

#print axioms finite_margins
end PaperScaleMargins
