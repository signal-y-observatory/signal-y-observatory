import SmallStallBudget
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! A common expectation for the lower and upper bounds in the finite
sampling argument. Keep the density constant and the diagonal term. -/

open scoped BigOperators
noncomputable section

namespace SameFamilyOverlap

theorem density_caps {ρ R t K Q M : ℝ} {d : ℕ}
    (hρ : 0 ≤ ρ) (ht : 0 < t) (hρmax : ρ ≤ R / t ^ 6)
    (hK : 0 ≤ K) (hQ : 0 ≤ Q) (hM : 0 < M) (hd : (d : ℝ) ≤ t ^ 4)
    (hpoint : 4 * R * K ≤ t) (hself : 4 * R * Q * t ^ 12 ≤ M) :
    4 * ρ * K / t ^ 12 ≤ 1 / t ^ 17 ∧
      (4 * ρ * Q * (d : ℝ) / t ^ 6) / M ≤ 1 / t ^ 20 := by
  constructor
  · calc
      _ ≤ 4 * (R / t ^ 6) * K / t ^ 12 := by gcongr
      _ = (4 * R * K) / t ^ 18 := by field_simp
      _ ≤ t / t ^ 18 := div_le_div_of_nonneg_right hpoint (pow_nonneg ht.le _)
      _ = _ := by field_simp
  · have hr : 0 ≤ R / t ^ 6 := hρ.trans hρmax
    have hD : 4 * ρ * Q * (d : ℝ) / t ^ 6 ≤ 4 * R * Q / t ^ 8 := by
      calc
        _ ≤ 4 * (R / t ^ 6) * Q * t ^ 4 / t ^ 6 := by gcongr
        _ = _ := by field_simp
    calc
      _ ≤ (4 * R * Q / t ^ 8) / M := div_le_div_of_nonneg_right hD hM.le
      _ ≤ _ := by
        apply (div_le_div_iff₀ hM (pow_pos ht 20)).2
        calc
          (4 * R * Q / t ^ 8) * t ^ 20 = 4 * R * Q * t ^ 12 := by field_simp
          _ ≤ 1 * M := by simpa using hself

/-- The lower bound need only hold on positive-probability families. The
same family law and the same ordered-pair average occur in the upper bound. -/
theorem incompatible {Ω : Type*} [Fintype Ω] (μ overlap : Ω → ℝ) (d : ℕ)
    {ρ R t K Q M p δ D η q : ℝ}
    (hμ : ∑ a, μ a = 1) (hμ₀ : ∀ a, 0 ≤ μ a)
    (hlower : ∀ a, 0 < μ a → (η * q) ^ 2 ≤ overlap a)
    (hproduct : 1 / t ^ 9 ≤ η * q)
    (hupper : (∑ a, μ a * overlap a) ≤
      ((M - 1) / M) * (δ * ((1 + 2 * p) ^ (d + d) - 1)) + D / M)
    (ht : 4 ≤ t) (hρ : 0 ≤ ρ) (hρmax : ρ ≤ R / t ^ 6)
    (hK : 0 ≤ K) (hQ : 0 ≤ Q) (hM : 1 ≤ M) (hd : (d : ℝ) ≤ t ^ 4)
    (hp : 0 ≤ p) (hp' : p ≤ 1 / t ^ 7) (hδ : 0 ≤ δ)
    (hδraw : δ ≤ 4 * ρ * K / t ^ 12) (hDraw : D ≤ 4 * ρ * Q * (d : ℝ) / t ^ 6)
    (hpoint : 4 * R * K ≤ t) (hself : 4 * R * Q * t ^ 12 ≤ M) : False := by
  have ht₀ : 0 < t := by linarith
  have hM₀ : 0 < M := by linarith
  obtain ⟨hδ', hD⟩ := density_caps hρ ht₀ hρmax hK hQ hM₀ hd hpoint hself
  have hL : 1 / t ^ 18 ≤ (η * q) ^ 2 := by
    calc
      _ = (1 / t ^ 9) ^ 2 := by field_simp
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hproduct 2
  have hexpect : (η * q) ^ 2 ≤ ∑ a, μ a * overlap a := by
    calc
      _ = ∑ a, μ a * (η * q) ^ 2 := by rw [← Finset.sum_mul, hμ, one_mul]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro a _
        rcases (hμ₀ a).eq_or_lt with hz | hpμ
        · simp [← hz]
        · exact mul_le_mul_of_nonneg_left (hlower a hpμ) hpμ.le
  have hgap := SmallStallBudget.gap_of_envelopes d ht hp hδ hM hd hp'
    (hδraw.trans hδ') ((div_le_div_of_nonneg_right hDraw hM₀.le).trans hD) hL
  exact (not_lt_of_ge (hexpect.trans hupper)) hgap

#print axioms density_caps
#print axioms incompatible
end SameFamilyOverlap
