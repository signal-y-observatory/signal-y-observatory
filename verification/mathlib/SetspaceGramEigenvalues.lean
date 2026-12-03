import SetspaceGramSpectral
namespace SignalY.SetspaceGramEigenvalues
open SignalY.SetspacePrimitiveCard SignalY.SetspaceGramMatrix SignalY.SetspaceGramSpectral
open Matrix
theorem eigenvalue_nonneg (n : ℕ) (i : Primitive n) :
    0 ≤ eigenvalues n i := by
  unfold eigenvalues
  rw [(hermitian n).eigenvalues_eq i]
  simpa [dotProduct, Pi.star_apply, star_trivial] using
    matrix_quadratic n (WithLp.ofLp ((hermitian n).eigenvectorBasis i))
#print axioms eigenvalue_nonneg
end SignalY.SetspaceGramEigenvalues
