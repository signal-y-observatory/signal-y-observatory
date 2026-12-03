import NiemeierMatrixSynthesis
import NiemeierStructuralDet
namespace SignalY.NiemeierGlue
 def rationalSynthesisMatrix : Matrix (Fin 24) (Fin 24) Rat := fun i j => (integerMatrix i j : Rat)
 theorem shared_matrix_conversion : originalMatrix = rationalSynthesisMatrix := by rfl
#print axioms shared_matrix_conversion
 theorem integer_matrix_gram_det : Matrix.det ((1 / 9 : Rat) • (rationalSynthesisMatrix * baseMatrix * rationalSynthesisMatrix.transpose)) = 1 := by
  rw [← shared_matrix_conversion, ← affine_binding]
  exact recovered_gram_det
#print axioms integer_matrix_gram_det
end SignalY.NiemeierGlue