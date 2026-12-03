import SetspacePrimitiveCard
namespace SignalY.SetspacePrimitiveVector
open SignalY.SetspacePrimitiveCard SignalY.SetspacePrimeField
open SignalY.SetspaceFieldGeometry SignalY.SetspaceFieldChannels
open SignalY.SetspaceFieldFiberBinding
noncomputable def harmonicTerm (n d : ℕ) (i : Fin (count n)) (u v : ℝ) : ℝ :=
  (exponentAt n i : ℝ) / ((∑ j : Fin (count n), (exponentAt n j : ℝ))+1) *
  Real.cos (primeAt n i * angle u v-mu n d) *
  gaussian (rho u v-(i.val+1:ℝ)/(count n+1))
noncomputable def radialTerm (n : ℕ) (i : Fin (count n)) (u v : ℝ) : ℝ :=
  gaussian (rho u v) / (count n+1) *
    Real.cos ((exponentAt n i+1)*Real.pi*rho u v+primeAt n i)
noncomputable def primitive (n : ℕ) (u v : ℝ) : Primitive n → ℝ
  | .inl d => parity (n % 2 == 0) u (rhoX n d.val u v) (rho u v) (angle u v) (mu n d.val)
  | .inr (.inl (d,i)) => harmonicTerm n d.val i u v
  | .inr (.inr (.inl i)) => (depths n).card * radialTerm n i u v
  | .inr (.inr (.inr d)) => phase n (mu n d.val) (rho u v)
theorem harmonic_recover (n d : ℕ) (u v : ℝ) :
    (∑ i : Fin (count n), harmonicTerm n d i u v) =
      SignalY.SetspaceFieldArithmetic.harmonic (exponentAt n) (primeAt n) (angle u v) (mu n d) (rho u v) := by
  rfl
theorem radial_recover (n : ℕ) (u v : ℝ) :
    (∑ i : Fin (count n), radialTerm n i u v) =
      SignalY.SetspaceFieldArithmetic.radial (exponentAt n) (primeAt n) (rho u v) := by
  unfold radialTerm SignalY.SetspaceFieldArithmetic.radial
  rw [Finset.mul_sum]
#print axioms harmonic_recover
#print axioms radial_recover
end SignalY.SetspacePrimitiveVector
