import SetspaceGramEigenvalues
namespace SignalY.SetspaceGramBackward
open SignalY.SetspacePrimitiveCard SignalY.SetspaceGramSpectral
open Matrix Unitary
noncomputable def forward (n : ℕ) (p : Primitive n → ℝ) : Primitive n → ℝ :=
  Matrix.mulVec (star (basis n : Matrix (Primitive n) (Primitive n) ℝ)) p
noncomputable def backward (n : ℕ) (q : Primitive n → ℝ) : Primitive n → ℝ :=
  Matrix.mulVec (basis n : Matrix (Primitive n) (Primitive n) ℝ) q
theorem recover_original (n : ℕ) (p : Primitive n → ℝ) :
    backward n (forward n p) = p := by
  unfold backward forward
  rw [Matrix.mulVec_mulVec]
  change Matrix.mulVec ((basis n : Matrix (Primitive n) (Primitive n) ℝ) * ((star (basis n)) : Matrix (Primitive n) (Primitive n) ℝ)) p = p
  have h : (basis n : Matrix (Primitive n) (Primitive n) ℝ) * star (basis n : Matrix (Primitive n) (Primitive n) ℝ) = 1 := Unitary.coe_mul_star_self (basis n)
  rw [h, Matrix.one_mulVec]
theorem recover_spectral (n : ℕ) (q : Primitive n → ℝ) :
    forward n (backward n q) = q := by
  unfold backward forward
  rw [Matrix.mulVec_mulVec, Unitary.coe_star_mul_self, Matrix.one_mulVec]
theorem displacement (n : ℕ) (a b : Primitive n → ℝ) :
    forward n (b-a) = forward n b - forward n a := by
  unfold forward
  exact Matrix.mulVec_sub _ _ _
#print axioms recover_original
#print axioms recover_spectral
#print axioms displacement
end SignalY.SetspaceGramBackward
