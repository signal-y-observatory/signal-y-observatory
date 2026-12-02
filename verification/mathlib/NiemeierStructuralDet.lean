import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic
import SignalY.NiemeierPivotOrder
open Matrix
namespace SignalY.NiemeierGlue
 def orderedMatrix : Matrix (Fin 24) (Fin 24) Rat := fun i j => entry orderedRows i.val j.val
 def upperCheck : Bool := (List.finRange 24).all fun i => (List.finRange 24).all fun j => decide (j < i → orderedMatrix i j = 0)
 theorem upperCheck_true : upperCheck = true := by native_decide
 theorem ordered_isUpper : orderedMatrix.IsUpperTriangular := by
  intro i j hij
  have h := upperCheck_true
  unfold upperCheck at h
  rw [List.all_eq_true] at h
  have hi := h i (by simp)
  rw [List.all_eq_true] at hi
  exact (of_decide_eq_true (hi j (by simp))) hij
 theorem ordered_det : orderedMatrix.det = (3 : Rat)^22 := by
  rw [Matrix.det_of_isUpperTriangular ordered_isUpper]
  native_decide
#print axioms ordered_det
 def originalMatrix : Matrix (Fin 24) (Fin 24) Rat := fun i j => entry rows i.val j.val
 def orderMap (i : Fin 24) : Fin 24 := Fin.ofNat 24 (pivotOrder[i.val]?.getD 0)
 def inverseOrder (i : Fin 24) : Fin 24 := Fin.ofNat 24 (if i.val = 6 then 1 else if i.val > 0 && i.val < 6 then i.val + 1 else i.val)
 def orderEquiv : Fin 24 ≃ Fin 24 where
  toFun := orderMap
  invFun := inverseOrder
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide
 def reindexCheck : Bool := (List.finRange 24).all fun i => (List.finRange 24).all fun j => decide (orderedMatrix i j = originalMatrix (orderEquiv i) (orderEquiv j))
 theorem reindexCheck_true : reindexCheck = true := by native_decide
 theorem ordered_binding : orderedMatrix = Matrix.reindex orderEquiv.symm orderEquiv.symm originalMatrix := by
  ext i j
  have h := reindexCheck_true
  unfold reindexCheck at h
  rw [List.all_eq_true] at h
  have hi := h i (by simp)
  rw [List.all_eq_true] at hi
  exact of_decide_eq_true (hi j (by simp))
 theorem original_det : originalMatrix.det = (3 : Rat)^22 := by
  rw [← Matrix.det_reindex_self orderEquiv.symm originalMatrix, ← ordered_binding]
  exact ordered_det
#print axioms original_det
 def e6Matrix : Matrix (Fin 6) (Fin 6) Rat := fun i j => entry g i.val j.val
 theorem e6_det : e6Matrix.det = 3 := by native_decide
 def fourBlocks : Matrix (Fin 6 × Fin 4) (Fin 6 × Fin 4) Rat := Matrix.blockDiagonal (fun _ : Fin 4 => e6Matrix)
 theorem fourBlocks_det : fourBlocks.det = (3 : Rat)^4 := by
  rw [fourBlocks, Matrix.det_blockDiagonal]
  simp [e6_det]
#print axioms fourBlocks_det
 def baseMatrix : Matrix (Fin 24) (Fin 24) Rat := fun i j => if i.val / 6 = j.val / 6 then entry g (i.val % 6) (j.val % 6) else 0
 def blockOrder : Fin 24 ≃ (Fin 6 × Fin 4) where
  toFun i := (Fin.ofNat 6 (i.val % 6), Fin.ofNat 4 (i.val / 6))
  invFun i := Fin.ofNat 24 (i.2.val * 6 + i.1.val)
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by rintro ⟨i,j⟩; fin_cases i <;> fin_cases j <;> decide
 def baseCheck : Bool := (List.finRange 24).all fun i => (List.finRange 24).all fun j => decide (baseMatrix i j = fourBlocks (blockOrder i) (blockOrder j))
 theorem baseCheck_true : baseCheck = true := by native_decide
 theorem base_binding : baseMatrix = Matrix.reindex blockOrder.symm blockOrder.symm fourBlocks := by
  ext i j
  have h := baseCheck_true
  unfold baseCheck at h
  rw [List.all_eq_true] at h
  have hi := h i (by simp)
  rw [List.all_eq_true] at hi
  exact of_decide_eq_true (hi j (by simp))
 theorem base_det_full : baseMatrix.det = (3 : Rat)^4 := by
  rw [base_binding, Matrix.det_reindex_self]
  exact fourBlocks_det
#print axioms base_det_full
 def recoveredGram : Matrix (Fin 24) (Fin 24) Rat := fun i j => entry explicitGram i.val j.val
 def affineCheck : Bool := (List.finRange 24).all fun i => (List.finRange 24).all fun j => decide (recoveredGram i j = ((1 / 9 : Rat) • (originalMatrix * baseMatrix * originalMatrix.transpose)) i j)
 theorem affineCheck_true : affineCheck = true := by native_decide
 theorem affine_binding : recoveredGram = (1 / 9 : Rat) • (originalMatrix * baseMatrix * originalMatrix.transpose) := by
  ext i j
  have h := affineCheck_true
  unfold affineCheck at h
  rw [List.all_eq_true] at h
  have hi := h i (by simp)
  rw [List.all_eq_true] at hi
  exact of_decide_eq_true (hi j (by simp))
 theorem recovered_gram_det : recoveredGram.det = 1 := by
  rw [affine_binding, Matrix.det_smul, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, original_det, base_det_full]
  norm_num
 theorem original_gram_det : Matrix.det (fun i j : Fin 24 => (entry gram24 i.val j.val : Rat)) = 1 := by
  rw [← original_gram_binding]
  exact recovered_gram_det
#print axioms original_gram_det
end SignalY.NiemeierGlue