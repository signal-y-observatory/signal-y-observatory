import SetspaceGramIntegral
namespace SignalY.SetspaceGramIntegralQuadratic
open MeasureTheory SignalY.SetspaceGramIntegral
theorem quadratic_recover {ι X : Type*} [Fintype ι] [MeasurableSpace X]
    (μ : Measure X) (P : ι → X → ℝ) (c : ι → ℝ)
    (h : ∀ i j, Integrable (fun x => P i x * P j x) μ) :
    (∑ i : ι, ∑ j : ι, c i * gram μ P i j * c j) =
      (1/4 : ℝ) * ∫ x, (∑ i : ι, c i * P i x)^2 ∂μ := by
  classical
  have hterm (i j : ι) : Integrable
      (fun x => c i * (P i x * P j x) * c j) μ :=
    ((h i j).const_mul (c i)).mul_const (c j)
  have hrow (i : ι) : Integrable
      (fun x => ∑ j : ι, c i * (P i x * P j x) * c j) μ :=
    integrable_finsetSum _ (fun j _ => hterm i j)
  have hpoint (x : X) :
      (∑ i : ι, c i * P i x)^2 =
        ∑ i : ι, ∑ j : ι, c i * (P i x * P j x) * c j := by
    rw [pow_two, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [hpoint]
  rw [integral_finsetSum _ (fun i _ => hrow i)]
  simp_rw [integral_finsetSum _ (fun j _ => hterm _ j)]
  simp_rw [Finset.mul_sum, integral_mul_const, integral_const_mul]
  unfold gram
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring
theorem gram_psd {ι X : Type*} [Fintype ι] [MeasurableSpace X]
    (μ : Measure X) (P : ι → X → ℝ) (c : ι → ℝ)
    (h : ∀ i j, Integrable (fun x => P i x * P j x) μ) :
    0 ≤ ∑ i : ι, ∑ j : ι, c i * gram μ P i j * c j := by
  rw [quadratic_recover μ P c h]
  exact integrated_square_nonneg μ P c
#print axioms quadratic_recover
#print axioms gram_psd
end SignalY.SetspaceGramIntegralQuadratic
