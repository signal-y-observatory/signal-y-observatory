import SetspaceGramQuadratic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
namespace SignalY.SetspaceGramIntegral
open MeasureTheory
noncomputable def gram {ι X : Type*} [MeasurableSpace X]
    (μ : Measure X) (P : ι → X → ℝ) (i j : ι) : ℝ :=
  (1/4 : ℝ) * ∫ x, P i x * P j x ∂μ
theorem gram_symm {ι X : Type*} [MeasurableSpace X]
    (μ : Measure X) (P : ι → X → ℝ) (i j : ι) :
    gram μ P i j = gram μ P j i := by
  unfold gram
  simp only [mul_comm (P i _) (P j _)]
theorem integrated_square_nonneg {ι X : Type*} [Fintype ι] [MeasurableSpace X]
    (μ : Measure X) (P : ι → X → ℝ) (c : ι → ℝ) :
    0 ≤ (1/4 : ℝ) * ∫ x, (∑ i : ι, c i * P i x)^2 ∂μ := by
  apply mul_nonneg (by norm_num)
  exact integral_nonneg (fun x => sq_nonneg _)
#print axioms gram_symm
#print axioms integrated_square_nonneg
end SignalY.SetspaceGramIntegral
