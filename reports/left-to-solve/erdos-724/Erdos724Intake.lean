import Mathlib.Analysis.Real.Sqrt
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Data.Nat.Prime.Basic

namespace SignalY.Erdos724Intake

open Filter
variable (maxMOLS : ℕ → ℕ)

/-- Pin the exact proposition, without invoking the upstream placeholder. -/
def Target : Prop :=
  ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, c * Real.sqrt (n : ℝ) ≤ (maxMOLS n : ℝ)

/-- If a class of orders already has the linear lower bound, the eventual
square-root question is equivalent to the uniform bound on its complement. -/
theorem target_iff_remaining (covered : ℕ → Prop)
    (hcovered : ∀ n, covered n → n - 1 ≤ maxMOLS n) :
    Target maxMOLS ↔ ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      ¬ covered n → c * Real.sqrt (n : ℝ) ≤ (maxMOLS n : ℝ) := by
  constructor
  · rintro ⟨c, hc, h⟩
    refine ⟨c, hc, ?_⟩
    filter_upwards [h] with n hn
    exact fun _ => hn
  · rintro ⟨c, hc, h⟩
    refine ⟨min c 1, lt_min hc zero_lt_one, ?_⟩
    filter_upwards [h, eventually_ge_atTop (3 : ℕ)] with n hn hlarge
    have hs : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
    by_cases hb : covered n
    · have hnreal : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hlarge
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n)] <;> norm_num
      have hlin : (n : ℝ) - 1 ≤ (maxMOLS n : ℝ) := by
        rw [← hcast]
        exact_mod_cast hcovered n hb
      have hsquare := Real.sq_sqrt (show 0 ≤ (n : ℝ) by positivity)
      have hroot : Real.sqrt (n : ℝ) ≤ (n : ℝ) - 1 := by
        nlinarith [sq_nonneg (Real.sqrt (n : ℝ) - 1)]
      calc
        min c 1 * Real.sqrt (n : ℝ) ≤ 1 * Real.sqrt (n : ℝ) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hs
        _ ≤ (maxMOLS n : ℝ) := by simpa using hroot.trans hlin
    · exact (mul_le_mul_of_nonneg_right (min_le_left c 1) hs).trans (hn hb)

/-- The prime-power lower bound is an explicit input, not the conjecture. -/
theorem target_iff_nonPrimePowers
    (hprime : ∀ p k : ℕ, p.Prime → 1 ≤ k → p ^ k - 1 ≤ maxMOLS (p ^ k)) :
    Target maxMOLS ↔ ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      (¬ ∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧ n = p ^ k) →
        c * Real.sqrt (n : ℝ) ≤ (maxMOLS n : ℝ) := by
  apply target_iff_remaining maxMOLS (fun n => ∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧ n = p ^ k)
  rintro _ ⟨p, k, hp, hk, rfl⟩
  exact hprime p k hp hk

#print axioms target_iff_nonPrimePowers

end SignalY.Erdos724Intake
