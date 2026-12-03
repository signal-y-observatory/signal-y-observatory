import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic
open Matrix
namespace SignalY.NiemeierGlue
 theorem affine_det_transform (C G0 G : Matrix (Fin 24) (Fin 24) Rat)
    (h : G = (1 / 9 : Rat) • (C * G0 * C.transpose)) :
    G.det = (1 / 9 : Rat)^24 * (C.det * G0.det * C.det) := by
  rw [h, Matrix.det_smul, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  simp
 theorem affine_det_one (C G0 G : Matrix (Fin 24) (Fin 24) Rat)
    (h : G = (1 / 9 : Rat) • (C * G0 * C.transpose))
    (hc : C.det = 3^22) (hg : G0.det = 3^4) : G.det = 1 := by
  rw [affine_det_transform C G0 G h, hc, hg]
  norm_num
#print axioms affine_det_transform
#print axioms affine_det_one
end SignalY.NiemeierGlue