import SetspacePrimitiveVector
namespace SignalY.SetspacePrimitiveSum
open SignalY.SetspacePrimitiveCard SignalY.SetspacePrimitiveVector
open SignalY.SetspacePrimeField SignalY.SetspaceFieldFiberBinding
open SignalY.SetspaceFieldGeometry SignalY.SetspaceFieldChannels
theorem primitive_sum (n : ℕ) (u v : ℝ) :
    (∑ i : Primitive n, primitive n u v i) =
      ∑ d ∈ depths n, actualChannel n d u v := by
  classical
  simp only [Primitive, Fintype.sum_sum_type, Fintype.sum_prod_type, primitive]
  simp_rw [harmonic_recover]
  rw [← Finset.mul_sum, radial_recover]
  unfold actualChannel channel
  simp only [Fiber, Finset.univ_eq_attach]
  rw [Finset.sum_attach (depths n) (fun d : ℕ => parity (n % 2 == 0) u (rhoX n d u v) (rho u v) (angle u v) (mu n d)), Finset.sum_attach (depths n) (fun d : ℕ => SignalY.SetspaceFieldArithmetic.harmonic (exponentAt n) (primeAt n) (angle u v) (mu n d) (rho u v)), Finset.sum_attach (depths n) (fun d : ℕ => phase n (mu n d) (rho u v))]
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_const, nsmul_eq_mul]
  ring
#print axioms primitive_sum
end SignalY.SetspacePrimitiveSum
