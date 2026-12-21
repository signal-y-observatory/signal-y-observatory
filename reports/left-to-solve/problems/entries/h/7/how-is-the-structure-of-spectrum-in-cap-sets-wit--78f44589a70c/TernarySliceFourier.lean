import Mathlib.Analysis.Complex.Norm
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Finite three-slice estimate behind Bateman–Katz, equation (8.1). -/

open scoped BigOperators
noncomputable section

namespace TernarySliceFourier

def phase (z : ℂ) (i : Fin 3) : ℂ := z ^ i.val

private theorem root_norm {z : ℂ} (hz : z ^ 3 = 1) : ‖z‖ = 1 := by
  have h := congrArg (fun w : ℂ => ‖w‖) hz
  rw [Complex.norm_pow, show ‖(1 : ℂ)‖ = 1 from Complex.norm_of_nonneg zero_le_one] at h
  have hf : (‖z‖ - 1) * (‖z‖ ^ 2 + ‖z‖ + 1) = 0 := by
    calc
      _ = ‖z‖ ^ 3 - 1 := by ring
      _ = 0 := sub_eq_zero.mpr h
  rcases mul_eq_zero.mp hf with h₁ | h₂
  · exact sub_eq_zero.mp h₁
  · nlinarith [norm_nonneg z, sq_nonneg ‖z‖]

theorem phase_cancel {z : ℂ} (hz : z ^ 3 = 1) (hn : z ≠ 1) :
    ∑ i : Fin 3, phase z i = 0 := by
  have hf : (z - 1) * (1 + z + z ^ 2) = 0 := by
    calc
      _ = z ^ 3 - 1 := by ring
      _ = 0 := sub_eq_zero.mpr hz
  have hs := (mul_eq_zero.mp hf).resolve_left (sub_ne_zero.mpr hn)
  simpa [phase, Fin.sum_univ_three] using hs

theorem phase_norm {z : ℂ} (hz : z ^ 3 = 1) (i : Fin 3) : ‖phase z i‖ = 1 := by
  simp [phase, Complex.norm_pow, root_norm hz]

/-- Subtract the same upper count from all three slices; the character sum is unchanged. -/
theorem bound_of_counts {z : ℂ} (hz : z ^ 3 = 1) (hn : z ≠ 1)
    (counts : Fin 3 → ℝ) (upper : ℝ) (h : ∀ i, counts i ≤ upper) :
    ‖∑ i : Fin 3, (counts i : ℂ) * phase z i‖ ≤ 3 * upper - ∑ i, counts i := by
  have hs : (∑ i : Fin 3, ((counts i - upper : ℝ) : ℂ) * phase z i) =
      ∑ i : Fin 3, (counts i : ℂ) * phase z i := by
    simp only [Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
      phase_cancel hz hn, mul_zero, sub_zero]
  rw [← hs]
  calc
    _ ≤ ∑ i : Fin 3, ‖((counts i - upper : ℝ) : ℂ) * phase z i‖ := norm_sum_le _ _
    _ = ∑ i : Fin 3, (upper - counts i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.norm_mul, phase_norm hz, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonpos (sub_nonpos.mpr (h i))]
      ring
    _ = _ := by rw [Finset.sum_sub_distrib]; simp [nsmul_eq_mul]

variable {α : Type*}

def sliceCount (A : Finset α) (label : α → Fin 3) (i : Fin 3) : ℕ :=
  (A.filter fun x => label x = i).card

theorem total_count (A : Finset α) (label : α → Fin 3) :
    A.card = ∑ i : Fin 3, sliceCount A label i :=
  Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)

theorem regroup (A : Finset α) (label : α → Fin 3) (z : ℂ) :
    (∑ x ∈ A, phase z (label x)) =
      ∑ i : Fin 3, (sliceCount A label i : ℂ) * phase z i := by
  rw [← Finset.sum_fiberwise' A label (phase z)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [sliceCount, nsmul_eq_mul]

/-- Ambient normalization, not division by the size of the retained fiber. -/
theorem normalized_bound (A : Finset α) (label : α → Fin 3) {z : ℂ}
    (hz : z ^ 3 = 1) (hn : z ≠ 1) {N : ℝ} (hN : 0 < N) (upper : ℝ)
    (h : ∀ i, (sliceCount A label i : ℝ) ≤ upper) :
    ‖(∑ x ∈ A, phase z (label x)) / (N : ℂ)‖ ≤
      (3 * upper - (A.card : ℝ)) / N := by
  have ht : (A.card : ℝ) = ∑ i : Fin 3, (sliceCount A label i : ℝ) := by
    exact_mod_cast total_count A label
  rw [Complex.norm_div, Complex.norm_of_nonneg hN.le, regroup, ht]
  apply div_le_div_of_nonneg_right _ hN.le
  simpa only [Complex.ofReal_natCast] using
    bound_of_counts hz hn (fun i => (sliceCount A label i : ℝ)) upper h

/-- A slice cap at mean + a and a retained total at least 3*mean - b give a budget 3*a+b. -/
theorem bound_from_caps (A : Finset α) (label : α → Fin 3) {z : ℂ}
    (hz : z ^ 3 = 1) (hn : z ≠ 1) {N : ℝ} (hN : 0 < N) (μ a b : ℝ)
    (h : ∀ i, (sliceCount A label i : ℝ) ≤ μ + a)
    (ht : 3 * μ - b ≤ (A.card : ℝ)) :
    ‖(∑ x ∈ A, phase z (label x)) / (N : ℂ)‖ ≤ (3 * a + b) / N := by
  exact (normalized_bound A label hz hn hN (μ + a) h).trans
    (div_le_div_of_nonneg_right (by linarith) hN.le)

end TernarySliceFourier

#print axioms TernarySliceFourier.phase_cancel
#print axioms TernarySliceFourier.bound_of_counts
#print axioms TernarySliceFourier.total_count
#print axioms TernarySliceFourier.regroup
#print axioms TernarySliceFourier.normalized_bound
#print axioms TernarySliceFourier.bound_from_caps
