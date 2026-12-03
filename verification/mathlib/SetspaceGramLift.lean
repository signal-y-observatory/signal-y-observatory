import SetspaceGramPeriodicity
namespace SignalY.SetspaceGramLift
open SignalY.SetspacePrimitiveCard SignalY.SetspacePrimitiveVector
open SignalY.SetspaceFieldGeometry SignalY.SetspaceFieldChannels
open SignalY.SetspacePrimeField SignalY.SetspaceGramPeriodicity
noncomputable def lifted (n : ℕ) (u v theta : ℝ) : Primitive n → ℝ
  | .inl d => parity (n % 2 == 0) u (rhoX n d.val u v) (rho u v) theta (mu n d.val)
  | .inr (.inl (d,i)) =>
      (exponentAt n i : ℝ) / ((∑ j : Fin (count n), (exponentAt n j : ℝ))+1) *
      Real.cos (primeAt n i * theta - mu n d.val) *
      gaussian (rho u v - (i.val+1:ℝ)/(count n+1))
  | .inr (.inr (.inl i)) => primitive n u v (.inr (.inr (.inl i)))
  | .inr (.inr (.inr d)) => primitive n u v (.inr (.inr (.inr d)))
theorem recover (n : ℕ) (u v : ℝ) (i : Primitive n) :
    lifted n u v (angle u v) i = primitive n u v i := by
  rcases i with d | (di | (j | d))
  · rfl
  · rcases di with ⟨d,i⟩
    rfl
  · rfl
  · rfl
theorem shift (n : ℕ) (u v theta : ℝ) (k : ℤ) (i : Primitive n) :
    lifted n u v (theta + (k : ℝ) * (2 * Real.pi)) i = lifted n u v theta i := by
  rcases i with d | (di | (j | d))
  · exact parity_shift _ _ _ _ _ _ k
  · rcases di with ⟨d,i⟩
    simp only [lifted, harmonic_shift]
  · rfl
  · rfl
#print axioms recover
#print axioms shift
end SignalY.SetspaceGramLift
