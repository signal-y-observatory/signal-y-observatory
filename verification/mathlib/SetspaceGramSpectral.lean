import SetspaceGramMatrix
import Mathlib.Analysis.Matrix.Spectrum
namespace SignalY.SetspaceGramSpectral
open SignalY.SetspacePrimitiveCard SignalY.SetspaceGramMatrix
open Matrix Unitary
open scoped Matrix
theorem hermitian (n : ℕ) : (matrix n).IsHermitian := by
  change (matrix n).conjTranspose = matrix n
  ext i j
  change star (matrix n j i) = matrix n i j
  rw [star_trivial]
  exact congrFun (congrFun (matrix_symm n) i) j
noncomputable def eigenvalues (n : ℕ) : Primitive n → ℝ :=
  (hermitian n).eigenvalues
noncomputable def basis (n : ℕ) : Matrix.unitaryGroup (Primitive n) ℝ :=
  (hermitian n).eigenvectorUnitary
theorem diagonal_recover (n : ℕ) :
    conjStarAlgAut ℝ _ (star (basis n)) (matrix n) =
      Matrix.diagonal (RCLike.ofReal ∘ eigenvalues n) :=
  (hermitian n).conjStarAlgAut_star_eigenvectorUnitary
#print axioms hermitian
#print axioms diagonal_recover
end SignalY.SetspaceGramSpectral
