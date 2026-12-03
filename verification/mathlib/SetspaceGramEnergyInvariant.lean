import SetspaceGramBackward
namespace SignalY.SetspaceGramEnergyInvariant
open SignalY.SetspacePrimitiveCard SignalY.SetspaceGramSpectral SignalY.SetspaceGramBackward
open Matrix Unitary
theorem energy_invariant (n : ℕ) (p : Primitive n → ℝ) :
    (∑ i, (forward n p i)^2) = ∑ i, (p i)^2 := by
  classical
  have h : (basis n : Matrix (Primitive n) (Primitive n) ℝ) * star (basis n : Matrix (Primitive n) (Primitive n) ℝ) = 1 :=
    Unitary.coe_mul_star_self (basis n)
  have ht : (star (basis n : Matrix (Primitive n) (Primitive n) ℝ)).transpose =
      (basis n : Matrix (Primitive n) (Primitive n) ℝ) := by
    ext i j
    change star ((basis n : Matrix (Primitive n) (Primitive n) ℝ) i j) = _
    rw [star_trivial]
  simp only [pow_two]
  change dotProduct (forward n p) (forward n p) = dotProduct p p
  unfold forward
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ht, Matrix.mulVec_mulVec]
  rw [h, Matrix.one_mulVec]
#print axioms energy_invariant
end SignalY.SetspaceGramEnergyInvariant
