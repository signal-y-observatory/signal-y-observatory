import NiemeierDeterminantBridge
import NiemeierIntegratedCarrier
namespace SignalY.NiemeierGlue
 theorem structural_bridge_det : recoveredGram.det = 1 := by
  exact affine_det_one originalMatrix baseMatrix recoveredGram affine_binding original_det base_det_full
 theorem synthesis_bridge_det : Matrix.det ((1 / 9 : Rat) • (rationalSynthesisMatrix * baseMatrix * rationalSynthesisMatrix.transpose)) = 1 := by
  rw [← shared_matrix_conversion, ← affine_binding]
  exact structural_bridge_det
#print axioms structural_bridge_det
#print axioms synthesis_bridge_det
end SignalY.NiemeierGlue