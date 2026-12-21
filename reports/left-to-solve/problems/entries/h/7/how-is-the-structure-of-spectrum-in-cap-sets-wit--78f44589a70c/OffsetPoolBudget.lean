import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Finite numerical bridge from the offset pool to the conditional stall budget.
The pool size is not the ambient dimension. The size hypotheses are explicit. -/
namespace OffsetPoolBudget

theorem reserve {P d t C : ℝ} (ht : 0 < t) (hP : 0 < P) (hd : 2 * d ≤ P)
    (hC : 2 * C * t ^ 7 ≤ P) :
    0 < P - d ∧ C / (P - d) ≤ 1 / t ^ 7 := by
  have hD : 0 < P - d := by linarith
  have ht7 : 0 < t ^ 7 := pow_pos ht 7
  refine ⟨hD, (div_le_div_iff₀ hD ht7).2 ?_⟩
  linarith

theorem from_size_envelopes {P d t C K L : ℝ} (ht : 4 ≤ t) (hL : 0 < L)
    (hpool : t ^ 12 ≤ P * L) (hcap : C ≤ K * t ^ 4) (hd0 : 0 ≤ d) (hlist : d ≤ t ^ 4)
    (hslack : 2 * K * L ≤ t) (hspace : 2 * L ≤ t ^ 8) :
    0 < P - d ∧ C / (P - d) ≤ 1 / t ^ 7 ∧ d * (C / (P - d)) ≤ 1 / 8 := by
  have ht0 : 0 < t := by linarith
  have ht4 : 0 < t ^ 4 := pow_pos ht0 4
  have hP : 0 < P :=
    pos_of_mul_pos_left ((pow_pos ht0 12).trans_le hpool) hL.le
  have hd : 2 * d ≤ P := by
    apply le_of_mul_le_mul_right _ hL
    calc
      (2 * d) * L = d * (2 * L) := by ring
      _ ≤ t ^ 4 * (2 * L) := mul_le_mul_of_nonneg_right hlist (by linarith)
      _ ≤ t ^ 4 * t ^ 8 := mul_le_mul_of_nonneg_left hspace ht4.le
      _ = t ^ 12 := by ring
      _ ≤ P * L := hpool
  have hC : 2 * C * t ^ 7 ≤ P := by
    apply le_of_mul_le_mul_right _ hL
    calc
      (2 * C * t ^ 7) * L = C * (2 * t ^ 7 * L) := by ring
      _ ≤ (K * t ^ 4) * (2 * t ^ 7 * L) :=
        mul_le_mul_of_nonneg_right hcap (by positivity)
      _ = (2 * K * L) * t ^ 11 := by ring
      _ ≤ t * t ^ 11 := mul_le_mul_of_nonneg_right hslack (pow_nonneg ht0.le 11)
      _ = t ^ 12 := by ring
      _ ≤ P * L := hpool
  obtain ⟨hD, hp⟩ := reserve ht0 hP hd hC
  refine ⟨hD, hp, ?_⟩
  calc
    d * (C / (P - d)) ≤ d * (1 / t ^ 7) := mul_le_mul_of_nonneg_left hp hd0
    _ ≤ t ^ 4 * (1 / t ^ 7) := mul_le_mul_of_nonneg_right hlist (by positivity)
    _ = 1 / t ^ 3 := by field_simp
    _ ≤ 1 / 8 := by
      apply (div_le_div_iff₀ (pow_pos ht0 3) (by norm_num : (0 : ℝ) < 8)).2
      have hc : (4 : ℝ) ^ 3 ≤ t ^ 3 := by gcongr
      norm_num at hc ⊢
      linarith

#print axioms reserve
#print axioms from_size_envelopes
end OffsetPoolBudget
