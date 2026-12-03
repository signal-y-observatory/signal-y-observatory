import SetspaceGramDomain
import Mathlib.LinearAlgebra.Matrix.PosDef
namespace SignalY.SetspaceGramMatrix
open SignalY.SetspacePrimitiveCard SignalY.SetspaceGramDomain
noncomputable def matrix (n : ℕ) : Matrix (Primitive n) (Primitive n) ℝ :=
  fun i j => actualGram n i j
theorem matrix_symm (n : ℕ) : (matrix n).transpose = matrix n := by
  ext i j
  exact SignalY.SetspaceGramIntegral.gram_symm squareMeasure
    (fun k (x : ℝ × ℝ) => SignalY.SetspacePrimitiveVector.primitive n x.1 x.2 k) j i
theorem matrix_quadratic (n : ℕ) (c : Primitive n → ℝ) :
    0 ≤ ∑ i : Primitive n, c i * (Matrix.mulVec (matrix n) c) i := by
  classical
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, matrix]
  simpa only [mul_assoc] using actual_gram_psd n c
#print axioms matrix_symm
#print axioms matrix_quadratic
end SignalY.SetspaceGramMatrix
