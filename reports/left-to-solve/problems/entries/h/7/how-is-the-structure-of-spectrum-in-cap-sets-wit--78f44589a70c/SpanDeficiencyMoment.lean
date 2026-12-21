import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Iterate conditional rank-stall bounds without an independence hypothesis. -/

open scoped BigOperators

noncomputable section

namespace SpanDeficiencyMoment

variable {S : Type*} [Fintype S]

/-- Each state can retain the entire prefix, so a row may depend on every prior draw. -/
def expected (W : ℕ → S → S → ℝ) (f : S → ℝ) : ℕ → ℕ → S → ℝ
  | 0, _, i => f i
  | n + 1, t, i => ∑ j, W t i j * expected W f n (t + 1) j

def stallMass (row : S → ℝ) (k : S → ℕ) (i : S) : ℝ :=
  ∑ j, if k j = k i + 1 then row j else 0

theorem one_step (row : S → ℝ) (k : S → ℕ) (i : S)
    (hn : ∑ j, row j = 1)
    (hstep : ∀ j, row j ≠ 0 → k j = k i ∨ k j = k i + 1) :
    (∑ j, row j * (3 : ℝ) ^ k j) =
      (1 + 2 * stallMass row k i) * (3 : ℝ) ^ k i := by
  calc
    _ = ∑ j, (row j + 2 * (if k j = k i + 1 then row j else 0)) *
        (3 : ℝ) ^ k i := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : row j = 0
      · simp [hj]
      · rcases hstep j hj with hk | hk
        · simp [hk]
        · rw [if_pos hk, hk, pow_succ]
          ring
    _ = _ := by
      rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hn, stallMass]

/-- Terminal payoffs bounded by 3^k - 1, including the nonzero intersection count,
are controlled by the conditional chance p of raising the deficiency in each row. -/
theorem expected_upper (W : ℕ → S → S → ℝ) (k : S → ℕ) (f : S → ℝ) (p : ℝ)
    (hp : 0 ≤ p) (hw : ∀ t i j, 0 ≤ W t i j) (hn : ∀ t i, ∑ j, W t i j = 1)
    (hstep : ∀ t i j, W t i j ≠ 0 → k j = k i ∨ k j = k i + 1)
    (hstall : ∀ t i, stallMass (W t i) k i ≤ p)
    (hf : ∀ i, f i ≤ (3 : ℝ) ^ k i - 1) (n t : ℕ) (i : S) :
    expected W f n t i ≤ (3 : ℝ) ^ k i * (1 + 2 * p) ^ n - 1 := by
  have hb : 0 ≤ 1 + 2 * p := by linarith
  induction n generalizing t i with
  | zero => simpa [expected] using hf i
  | succ n ih =>
    rw [expected]
    calc
      _ ≤ ∑ j, W t i j * ((3 : ℝ) ^ k j * (1 + 2 * p) ^ n - 1) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih (t + 1) j) (hw t i j)
      _ = (∑ j, W t i j * (3 : ℝ) ^ k j) * (1 + 2 * p) ^ n - 1 := by
        simp only [mul_sub, mul_one, ← mul_assoc]
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hn]
      _ ≤ ((1 + 2 * p) * (3 : ℝ) ^ k i) * (1 + 2 * p) ^ n - 1 := by
        rw [one_step (W t i) k i (hn t i) (hstep t i)]
        have hfactor : 1 + 2 * stallMass (W t i) k i ≤ 1 + 2 * p := by
          linarith [hstall t i]
        exact sub_le_sub_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hfactor (pow_nonneg (by norm_num) _))
            (pow_nonneg hb _)) _
      _ = _ := by rw [pow_succ (1 + 2 * p)]; ring

theorem expected_from_zero (W : ℕ → S → S → ℝ) (k : S → ℕ) (f : S → ℝ) (p : ℝ)
    (hp : 0 ≤ p) (hw : ∀ t i j, 0 ≤ W t i j) (hn : ∀ t i, ∑ j, W t i j = 1)
    (hstep : ∀ t i j, W t i j ≠ 0 → k j = k i ∨ k j = k i + 1)
    (hstall : ∀ t i, stallMass (W t i) k i ≤ p)
    (hf : ∀ i, f i ≤ (3 : ℝ) ^ k i - 1) (n : ℕ) (i : S) (hi : k i = 0) :
    expected W f n 0 i ≤ (1 + 2 * p) ^ n - 1 := by
  simpa [hi] using expected_upper W k f p hp hw hn hstep hstall hf n 0 i

end SpanDeficiencyMoment

#print axioms SpanDeficiencyMoment.one_step
#print axioms SpanDeficiencyMoment.expected_upper
#print axioms SpanDeficiencyMoment.expected_from_zero
