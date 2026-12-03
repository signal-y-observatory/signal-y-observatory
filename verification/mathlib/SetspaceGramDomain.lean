import SetspacePrimitiveBound
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
namespace SignalY.SetspaceGramDomain
open MeasureTheory
open SignalY.SetspacePrimitiveCard SignalY.SetspacePrimitiveVector
open SignalY.SetspacePrimitiveBound SignalY.SetspacePrimitiveMeasurableFull
open SignalY.SetspaceFieldFiberBinding SignalY.SetspaceGramIntegrability
def domain : Set (ℝ × ℝ) :=
  Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1
noncomputable def squareMeasure : Measure (ℝ × ℝ) := volume.restrict domain
instance : IsFiniteMeasure squareMeasure := by
  unfold squareMeasure
  exact ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ]
    simp only [Set.univ_inter]
    exact ((isCompact_Icc.prod isCompact_Icc).measure_lt_top)⟩
theorem coordinate_bound_ae (n : ℕ) (i : Primitive n) :
    ∀ᵐ x ∂squareMeasure, ‖primitive n x.1 x.2 i‖ ≤ 2 + ((depths n).card : ℝ) := by
  unfold squareMeasure
  apply (ae_restrict_iff' (measurableSet_Icc.prod measurableSet_Icc)).2
  filter_upwards [] with x hx
  rw [Real.norm_eq_abs]
  exact primitive_bound n i x.1 x.2 (abs_le.mpr hx.1)
theorem actual_pair_integrable (n : ℕ) (i j : Primitive n) :
    Integrable (fun x : ℝ × ℝ => primitive n x.1 x.2 i * primitive n x.1 x.2 j)
      squareMeasure := by
  exact pair_integrable squareMeasure (fun i x => primitive n x.1 x.2 i)
    (fun _ => 2 + ((depths n).card : ℝ))
    (primitive_measurable n) (coordinate_bound_ae n) i j
noncomputable def actualGram (n : ℕ) (i j : Primitive n) : ℝ :=
  SignalY.SetspaceGramIntegral.gram squareMeasure (fun i x => primitive n x.1 x.2 i) i j
theorem actual_gram_psd (n : ℕ) (c : Primitive n → ℝ) :
    0 ≤ ∑ i : Primitive n, ∑ j : Primitive n, c i * actualGram n i j * c j :=
  SignalY.SetspaceGramIntegralQuadratic.gram_psd squareMeasure
    (fun i x => primitive n x.1 x.2 i) c (actual_pair_integrable n)
#print axioms coordinate_bound_ae
#print axioms actual_pair_integrable
#print axioms actual_gram_psd
end SignalY.SetspaceGramDomain
