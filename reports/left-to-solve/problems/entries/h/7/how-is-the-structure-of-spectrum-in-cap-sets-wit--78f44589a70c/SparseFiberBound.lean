import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite bookkeeping for the removal of unusually sparse fibers in
Bateman–Katz, Section 8. Only the fixed mean and the upper bound are used. -/

open scoped BigOperators

noncomputable section

namespace SparseFiberBound

variable {I : Type*} [Fintype I]

def sparse (f : I → ℝ) (μ b : ℝ) : Finset I :=
  Finset.univ.filter fun i => f i ≤ μ - b

/-- A low slice costs its deficit b and forfeits its possible surplus a. -/
theorem sparse_count_mul (f : I → ℝ) (μ a b : ℝ)
    (htotal : ∑ i, f i = (Fintype.card I : ℝ) * μ)
    (hupper : ∀ i, f i ≤ μ + a) :
    ((sparse f μ b).card : ℝ) * (a + b) ≤ (Fintype.card I : ℝ) * a := by
  classical
  have hpoint (i : I) :
      f i ≤ μ + a - (if f i ≤ μ - b then a + b else 0) := by
    split_ifs with h
    · linarith
    · simpa using hupper i
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset I)) (fun i _ => hpoint i)
  rw [Finset.sum_sub_distrib, htotal] at hs
  have hcharge : (∑ i, if f i ≤ μ - b then a + b else 0) =
      ((sparse f μ b).card : ℝ) * (a + b) := by
    rw [← Finset.sum_filter]
    simp [sparse, nsmul_eq_mul]
  rw [hcharge] at hs
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  linarith

theorem sparse_count (f : I → ℝ) (μ a b : ℝ)
    (htotal : ∑ i, f i = (Fintype.card I : ℝ) * μ)
    (hupper : ∀ i, f i ≤ μ + a) (hab : 0 < a + b) :
    ((sparse f μ b).card : ℝ) ≤ (Fintype.card I : ℝ) * (a / (a + b)) := by
  rw [← mul_div_assoc]
  exact (le_div_iff₀ hab).2 (sparse_count_mul f μ a b htotal hupper)

/-- For nonnegative slice counts, removing the sparse slices loses at most
the same fraction of the total mass. No Fourier estimate is used here. -/
theorem sparse_mass (f : I → ℝ) (μ a b : ℝ)
    (htotal : ∑ i, f i = (Fintype.card I : ℝ) * μ)
    (hupper : ∀ i, f i ≤ μ + a) (hμ : 0 ≤ μ) (hb : 0 ≤ b) (hab : 0 < a + b) :
    ∑ i ∈ sparse f μ b, f i ≤ (a / (a + b)) * ∑ i, f i := by
  classical
  calc
    _ ≤ ∑ _i ∈ sparse f μ b, μ := by
      refine Finset.sum_le_sum fun i hi => ?_
      have h : f i ≤ μ - b := (Finset.mem_filter.mp hi).2
      linarith
    _ = ((sparse f μ b).card : ℝ) * μ := by simp [nsmul_eq_mul]
    _ ≤ ((Fintype.card I : ℝ) * (a / (a + b))) * μ :=
      mul_le_mul_of_nonneg_right (sparse_count f μ a b htotal hupper hab) hμ
    _ = _ := by rw [htotal]; ring

end SparseFiberBound

#print axioms SparseFiberBound.sparse_count
#print axioms SparseFiberBound.sparse_mass
