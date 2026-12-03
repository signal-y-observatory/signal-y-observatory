import SetspaceGramIntegralQuadratic
namespace SignalY.SetspaceGramIntegrability
open MeasureTheory SignalY.SetspaceGramIntegralQuadratic
theorem pair_integrable {ι X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (P : ι → X → ℝ)
    (M : ι → ℝ) (hm : ∀ i, Measurable (P i))
    (hb : ∀ i, ∀ᵐ x ∂μ, ‖P i x‖ ≤ M i) (i j : ι) :
    Integrable (fun x => P i x * P j x) μ := by
  apply Integrable.of_bound ((hm i).mul (hm j)).aestronglyMeasurable (M i * M j)
  filter_upwards [hb i, hb j] with x hi hj
  change ‖P i x * P j x‖ ≤ M i * M j
  rw [norm_mul]
  exact mul_le_mul hi hj (norm_nonneg _) (le_trans (norm_nonneg _) hi)
theorem bounded_gram_psd {ι X : Type*} [Fintype ι] [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (P : ι → X → ℝ)
    (M : ι → ℝ) (hm : ∀ i, Measurable (P i))
    (hb : ∀ i, ∀ᵐ x ∂μ, ‖P i x‖ ≤ M i) (c : ι → ℝ) :
    0 ≤ ∑ i : ι, ∑ j : ι, c i * SignalY.SetspaceGramIntegral.gram μ P i j * c j :=
  gram_psd μ P c (pair_integrable μ P M hm hb)
#print axioms pair_integrable
#print axioms bounded_gram_psd
end SignalY.SetspaceGramIntegrability
