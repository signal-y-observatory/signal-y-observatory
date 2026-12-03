import SetspaceGramEnergyInvariant
namespace SignalY.SetspaceGramModeIntegral
open MeasureTheory Matrix
open SignalY.SetspacePrimitiveCard SignalY.SetspacePrimitiveVector
open SignalY.SetspaceGramDomain SignalY.SetspaceGramMatrix SignalY.SetspaceGramSpectral
noncomputable def coefficient (n : ℕ) (j : Primitive n) : Primitive n → ℝ :=
  WithLp.ofLp ((hermitian n).eigenvectorBasis j)
noncomputable def mode (n : ℕ) (j : Primitive n) (x : ℝ × ℝ) : ℝ :=
  ∑ i : Primitive n, coefficient n j i * primitive n x.1 x.2 i
theorem eigenvalue_integral (n : ℕ) (j : Primitive n) :
    eigenvalues n j = (1/4 : ℝ) * ∫ x, (mode n j x)^2 ∂squareMeasure := by
  calc
    eigenvalues n j = ∑ i : Primitive n, coefficient n j i *
        Matrix.mulVec (matrix n) (coefficient n j) i := by
      unfold eigenvalues coefficient
      rw [(hermitian n).eigenvalues_eq j]
      simp [dotProduct, Pi.star_apply, star_trivial]
    _ = ∑ i : Primitive n, ∑ k : Primitive n,
        coefficient n j i * actualGram n i k * coefficient n j k := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, matrix, mul_assoc]
    _ = _ := SignalY.SetspaceGramIntegralQuadratic.quadratic_recover squareMeasure
      (fun i x => primitive n x.1 x.2 i) (coefficient n j) (actual_pair_integrable n)
#print axioms eigenvalue_integral
end SignalY.SetspaceGramModeIntegral
