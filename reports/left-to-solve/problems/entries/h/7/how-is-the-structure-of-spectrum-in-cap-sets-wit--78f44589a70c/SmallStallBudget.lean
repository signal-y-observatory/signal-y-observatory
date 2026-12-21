import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! An explicit linear upper bound for the small conditional stall budget. -/

noncomputable section

namespace SmallStallBudget

theorem power_le_reciprocal (n : ℕ) {x : ℝ} (hx : 0 ≤ x) (h : (n : ℝ) * x < 1) :
    (1 + x) ^ n ≤ 1 / (1 - (n : ℝ) * x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Nat.cast_succ] at h ⊢
    have hn : (n : ℝ) * x < 1 := by linarith
    have hd : 0 < 1 - (n : ℝ) * x := sub_pos.mpr hn
    have hd' : 0 < 1 - ((n : ℝ) + 1) * x := sub_pos.mpr h
    have h₁ : 0 ≤ 1 + x := by linarith
    have h₂ : 0 ≤ ((n : ℝ) + 1) * x ^ 2 :=
      mul_nonneg (by positivity) (sq_nonneg _)
    apply (le_div_iff₀ hd').2
    rw [pow_succ, mul_assoc]
    calc
      _ ≤ (1 / (1 - (n : ℝ) * x)) * ((1 + x) * (1 - ((n : ℝ) + 1) * x)) :=
        mul_le_mul_of_nonneg_right (ih hn) (mul_nonneg h₁ hd'.le)
      _ ≤ (1 / (1 - (n : ℝ) * x)) * (1 - (n : ℝ) * x) :=
        mul_le_mul_of_nonneg_left (by nlinarith only [h₂]) (div_nonneg zero_le_one hd.le)
      _ = 1 := by field_simp

theorem power_sub_one_le_linear (n : ℕ) {x : ℝ} (hx : 0 ≤ x)
    (h : (n : ℝ) * x ≤ 1 / 2) :
    (1 + x) ^ n - 1 ≤ 2 * ((n : ℝ) * x) := by
  have hlt : (n : ℝ) * x < 1 := by linarith
  have hd := sub_pos.mpr hlt
  have hn : 0 ≤ (n : ℝ) * x := mul_nonneg (Nat.cast_nonneg _) hx
  calc
    _ ≤ 1 / (1 - (n : ℝ) * x) - 1 := sub_le_sub_right (power_le_reciprocal n hx hlt) _
    _ = ((n : ℝ) * x) / (1 - (n : ℝ) * x) := by field_simp; ring
    _ ≤ _ := by
      apply (div_le_iff₀ hd).2
      nlinarith only [mul_nonneg hn (show 0 ≤ 1 - 2 * ((n : ℝ) * x) by linarith)]

/-- At most 4 * n * p in excess over one, when 2 * n * p is at most one half. -/
theorem moment_linear (n : ℕ) {p : ℝ} (hp : 0 ≤ p) (h : 2 * (n : ℝ) * p ≤ 1 / 2) :
    (1 + 2 * p) ^ n - 1 ≤ 4 * (n : ℝ) * p := by
  have hh := power_sub_one_le_linear n (show 0 ≤ 2 * p by positivity)
    (show (n : ℝ) * (2 * p) ≤ 1 / 2 by linarith)
  convert hh using 1
  ring

/-- Specialize to two lists of length d and multiply by the per-frequency energy cap. -/
theorem two_list_linear (d : ℕ) {p δ : ℝ} (hp : 0 ≤ p) (hδ : 0 ≤ δ)
    (h : (d : ℝ) * p ≤ 1 / 8) :
    δ * ((1 + 2 * p) ^ (d + d) - 1) ≤ 8 * δ * (d : ℝ) * p := by
  have hh := moment_linear (d + d) hp (by push_cast; linarith)
  calc
    _ ≤ δ * (4 * ((d + d : ℕ) : ℝ) * p) := mul_le_mul_of_nonneg_left hh hδ
    _ = _ := by push_cast; ring

/-- A per-pair average keeps a D/M diagonal allowance. -/
theorem family_linear (d : ℕ) {p δ D M : ℝ}
    (hp : 0 ≤ p) (hδ : 0 ≤ δ) (hM : 1 ≤ M) (h : (d : ℝ) * p ≤ 1 / 8) :
    ((M - 1) / M) * (δ * ((1 + 2 * p) ^ (d + d) - 1)) + D / M ≤
      8 * δ * (d : ℝ) * p + D / M := by
  have hMpos : 0 < M := by linarith
  have hc₀ : 0 ≤ (M - 1) / M := div_nonneg (sub_nonneg.mpr hM) hMpos.le
  have hc₁ : (M - 1) / M ≤ 1 := (div_le_iff₀ hMpos).2 (by linarith)
  have hpos : 0 ≤ 8 * δ * (d : ℝ) * p := by positivity
  calc
    _ ≤ ((M - 1) / M) * (8 * δ * (d : ℝ) * p) + D / M :=
      add_le_add_left (mul_le_mul_of_nonneg_left (two_list_linear d hp hδ h) hc₀) _
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_right hc₁ hpos
      simpa only [one_mul] using add_le_add_left hh (D / M)

/-- One exact set of envelopes sufficient for a strict gap. Taking t as a sixth
root of the dimension parameter leaves slack in the exponents. This lemma does
not assert that any particular spectrum meets these input bounds. -/
theorem gap_of_envelopes (d : ℕ) {t p δ D M lower : ℝ}
    (ht : 4 ≤ t) (hp : 0 ≤ p) (hδ : 0 ≤ δ) (hM : 1 ≤ M)
    (hd : (d : ℝ) ≤ t ^ 4) (hp' : p ≤ 1 / t ^ 7) (hδ' : δ ≤ 1 / t ^ 17)
    (hD : D / M ≤ 1 / t ^ 20) (hL : 1 / t ^ 18 ≤ lower) :
    ((M - 1) / M) * (δ * ((1 + 2 * p) ^ (d + d) - 1)) + D / M < lower := by
  have ht₀ : 0 < t := by linarith
  have ht₃ : (8 : ℝ) ≤ t ^ 3 := by
    calc
      _ = (2 : ℝ) ^ 3 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith) 3
  have hdp : (d : ℝ) * p ≤ 1 / t ^ 3 := by
    calc
      _ ≤ t ^ 4 * (1 / t ^ 7) := mul_le_mul hd hp' hp (pow_nonneg ht₀.le _)
      _ = _ := by field_simp
  have hsmall : (d : ℝ) * p ≤ 1 / 8 :=
    hdp.trans (div_le_div_of_nonneg_left zero_le_one (by norm_num) ht₃)
  have ht₂ : (9 : ℝ) < t ^ 2 := by
    calc
      _ < (4 : ℝ) ^ 2 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) ht 2
  calc
    _ ≤ 8 * δ * (d : ℝ) * p + D / M := family_linear d hp hδ hM hsmall
    _ ≤ 8 * ((1 / t ^ 17) * (1 / t ^ 3)) + 1 / t ^ 20 := by
      rw [mul_assoc (8 * δ)]
      have hmul := mul_le_mul hδ' hdp (mul_nonneg (Nat.cast_nonneg _) hp)
        (div_nonneg zero_le_one (pow_nonneg ht₀.le _))
      rw [mul_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_left hmul (by norm_num)) hD
    _ = 9 / t ^ 20 := by field_simp; ring
    _ < 1 / t ^ 18 := by
      apply lt_of_mul_lt_mul_of_nonneg_right _ (pow_nonneg ht₀.le 20)
      calc
        _ = 9 := by field_simp
        _ < t ^ 2 := ht₂
        _ = _ := by field_simp
    _ ≤ lower := hL

end SmallStallBudget

#print axioms SmallStallBudget.power_le_reciprocal
#print axioms SmallStallBudget.moment_linear
#print axioms SmallStallBudget.two_list_linear
#print axioms SmallStallBudget.family_linear
#print axioms SmallStallBudget.gap_of_envelopes
