import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Distinguish pairs of sample positions from equality of their sampled values. -/

open scoped BigOperators Classical
noncomputable section

namespace SampledSpanFamily

variable {I A : Type*} [Fintype I] [Fintype A]

def law (μ : A → ℝ) (f : I → A) : ℝ := ∏ i, μ (f i)

def pairMean (μ : A → ℝ) (cost : A → A → ℝ) : ℝ :=
  ∑ a, ∑ b, μ a * μ b * cost a b

def offDiagonal (cost : A → A → ℝ) (f : I → A) : ℝ :=
  ∑ i : I, ∑ j ∈ Finset.univ.erase i, cost (f i) (f j)

theorem law_total (μ : A → ℝ) (hμ : ∑ a, μ a = 1) :
    ∑ f : I → A, law μ f = 1 := by
  unfold law
  rw [← Fintype.prod_sum]
  simp [hμ]

private theorem pair_mass (μ : A → ℝ) (hμ : ∑ a, μ a = 1)
    {i j : I} (hij : i ≠ j) (a b : A) :
    (∑ f ∈ (Finset.univ : Finset (I → A)).filter (fun f => (f i, f j) = (a, b)), law μ f) =
      μ a * μ b := by
  let picks : I → Finset A := fun k =>
    if k = i then {a} else if k = j then {b} else Finset.univ
  have hf : (Finset.univ : Finset (I → A)).filter (fun f => (f i, f j) = (a, b)) =
      Fintype.piFinset picks := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq,
      Fintype.mem_piFinset]
    constructor
    · rintro ⟨ha, hb⟩ k
      by_cases hi : k = i
      · simpa [picks, hi] using ha
      · by_cases hj : k = j
        · simpa [picks, hj, Ne.symm hij] using hb
        · simp [picks, hi, hj]
    · intro h
      exact ⟨by simpa [picks] using h i, by simpa [picks, Ne.symm hij] using h j⟩
  rw [hf]
  unfold law
  rw [← Finset.prod_univ_sum picks (fun (_ : I) x => μ x)]
  have hi : i ∈ (Finset.univ : Finset I) := Finset.mem_univ _
  have hj : j ∈ (Finset.univ : Finset I).erase i :=
    Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ _⟩
  rw [← Finset.mul_prod_erase _ _ hi, ← Finset.mul_prod_erase _ _ hj]
  simp only [picks, if_pos rfl, if_neg (Ne.symm hij), Finset.sum_singleton]
  have hrest : (∏ k ∈ ((Finset.univ : Finset I).erase i).erase j,
      ∑ x ∈ picks k, μ x) = 1 := by
    refine Finset.prod_eq_one fun k hk => ?_
    have h' := Finset.mem_erase.mp hk
    simp [picks, h'.1, (Finset.mem_erase.mp h'.2).1, hμ]
  rw [hrest]
  simp

theorem distinct_positions (μ : A → ℝ) (hμ : ∑ a, μ a = 1) (cost : A → A → ℝ)
    {i j : I} (hij : i ≠ j) :
    ∑ f : I → A, law μ f * cost (f i) (f j) = pairMean μ cost := by
  rw [← Finset.sum_fiberwise (Finset.univ : Finset (I → A)) (fun f => (f i, f j))]
  calc
    _ = ∑ p : A × A, μ p.1 * μ p.2 * cost p.1 p.2 := by
      refine Finset.sum_congr rfl fun p _ => ?_
      calc
        _ = ∑ f ∈ (Finset.univ : Finset (I → A)).filter (fun f => (f i, f j) = p),
            law μ f * cost p.1 p.2 := by
          refine Finset.sum_congr rfl fun f hf => ?_
          have h := (Finset.mem_filter.mp hf).2
          rw [← h]
        _ = _ := by rw [← Finset.sum_mul, pair_mass μ hμ hij]
    _ = _ := by rw [← Finset.univ_product_univ, Finset.sum_product]; rfl

omit [Fintype A] in
theorem total_split (cost : A → A → ℝ) (f : I → A) :
    ∑ i : I, ∑ j : I, cost (f i) (f j) =
      offDiagonal cost f + ∑ i : I, cost (f i) (f i) := by
  unfold offDiagonal
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (Finset.sum_erase_add _ _ (Finset.mem_univ i)).symm

/-- Distinct sample positions have the two-draw law even when their values coincide. -/
theorem expected_offDiagonal (μ : A → ℝ) (hμ : ∑ a, μ a = 1) (cost : A → A → ℝ) :
    ∑ f : I → A, law μ f * offDiagonal cost f =
      (Fintype.card I : ℝ) * ((Fintype.card I - 1 : ℕ) : ℝ) * pairMean μ cost := by
  unfold offDiagonal
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ i : I, ∑ j ∈ Finset.univ.erase i, pairMean μ cost := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj => ?_
      exact distinct_positions μ hμ cost (Ne.symm (Finset.mem_erase.mp hj).1)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, nsmul_eq_mul]
      rw [mul_assoc]

/-- Use a separate bound for each self-pair; it need not obey the distinct-draw bound. -/
theorem expected_total_le (μ : A → ℝ) (hμ : ∑ a, μ a = 1) (hm : ∀ a, 0 ≤ μ a)
    (cost : A → A → ℝ) (cap : ℝ) (hcap : ∀ a, cost a a ≤ cap) :
    ∑ f : I → A, law μ f * (∑ i : I, ∑ j : I, cost (f i) (f j)) ≤
      (Fintype.card I : ℝ) * ((Fintype.card I - 1 : ℕ) : ℝ) * pairMean μ cost +
        (Fintype.card I : ℝ) * cap := by
  simp_rw [total_split, mul_add]
  rw [Finset.sum_add_distrib, expected_offDiagonal μ hμ]
  apply add_le_add_right
  calc
    _ ≤ ∑ f : I → A, law μ f * ((Fintype.card I : ℝ) * cap) := by
      refine Finset.sum_le_sum fun f _ => mul_le_mul_of_nonneg_left ?_ ?_
      · simpa [nsmul_eq_mul] using
          (Finset.sum_le_sum (s := (Finset.univ : Finset I)) (fun i _ => hcap (f i)))
      · exact Finset.prod_nonneg fun i _ => hm (f i)
    _ = _ := by rw [← Finset.sum_mul, law_total μ hμ, one_mul]

end SampledSpanFamily

#print axioms SampledSpanFamily.law_total
#print axioms SampledSpanFamily.distinct_positions
#print axioms SampledSpanFamily.total_split
#print axioms SampledSpanFamily.expected_offDiagonal
#print axioms SampledSpanFamily.expected_total_le
