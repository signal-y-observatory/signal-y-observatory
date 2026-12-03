import SetspaceGramModeIntegral
namespace SignalY.SetspaceGramZeroMode
open MeasureTheory
open SignalY.SetspacePrimitiveCard SignalY.SetspacePrimitiveVector
open SignalY.SetspaceGramDomain SignalY.SetspaceGramSpectral SignalY.SetspaceGramModeIntegral
theorem mode_square_integrable (n : ℕ) (j : Primitive n) :
    Integrable (fun x => (mode n j x)^2) squareMeasure := by
  classical
  have hp (x : ℝ × ℝ) :
      (mode n j x)^2 = ∑ i : Primitive n, ∑ k : Primitive n,
        coefficient n j i * (primitive n x.1 x.2 i * primitive n x.1 x.2 k) * coefficient n j k := by
    unfold mode
    rw [pow_two, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro k _
    ring
  simp_rw [hp]
  exact integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun k _ =>
    ((actual_pair_integrable n i k).const_mul (coefficient n j i)).mul_const (coefficient n j k)))
theorem zero_mode_ae (n : ℕ) (j : Primitive n) :
    eigenvalues n j = 0 ↔ ∀ᵐ x ∂squareMeasure, mode n j x = 0 := by
  rw [eigenvalue_integral]
  have h := integral_eq_zero_iff_of_nonneg
    (fun x => sq_nonneg (mode n j x)) (mode_square_integrable n j)
  constructor
  · intro hz
    have hz' : (∫ x, (mode n j x)^2 ∂squareMeasure) = 0 := by linarith
    filter_upwards [h.mp hz'] with x hx
    change (mode n j x)^2 = 0 at hx
    by_contra hn
    exact (pow_ne_zero 2 hn) hx
  · intro hz
    have hz' : (fun x => (mode n j x)^2) =ᵐ[squareMeasure] 0 := by
      filter_upwards [hz] with x hx
      simp [hx]
    rw [h.mpr hz', mul_zero]
#print axioms mode_square_integrable
#print axioms zero_mode_ae
end SignalY.SetspaceGramZeroMode
