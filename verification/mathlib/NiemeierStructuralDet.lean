import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic
import SignalY.NiemeierPivotOrder
open Matrix
namespace SignalY.NiemeierGlue
 def orderedMatrix : Matrix (Fin 24) (Fin 24) Rat := fun i j => entry orderedRows i.val j.val
 def upperCheck : Bool := (List.finRange 24).all fun i => (List.finRange 24).all fun j => decide (j < i → orderedMatrix i j = 0)
 theorem ordered_isUpper : orderedMatrix.IsUpperTriangular := by
  intro i j hij
  have h := ordered_entry_below_zero i.val j.val i.isLt hij
  change (entry orderedRows i.val j.val : Rat) = 0
  exact_mod_cast h

 theorem upperCheck_true : upperCheck = true := by
  apply List.all_eq_true.mpr
  intro i _
  apply List.all_eq_true.mpr
  intro j _
  exact decide_eq_true (fun h => ordered_isUpper h)

 private theorem ordered_diagonal_value (i : Fin 24) :
    orderedMatrix i i = if i.val < 2 then 1 else 3 := by
  change (entry orderedRows i.val i.val : Rat) = if i.val < 2 then 1 else 3
  have h := ordered_diag_entry i.val i.isLt
  by_cases hi : i.val < 2
  · rw [ite_eq_left hi]
    have h' : entry orderedRows i.val i.val = 1 := by simpa only [ite_eq_left hi] using h
    exact_mod_cast h'
  · rw [ite_eq_right hi]
    have h' : entry orderedRows i.val i.val = 3 := by simpa only [ite_eq_right hi] using h
    exact_mod_cast h'

 theorem ordered_det : orderedMatrix.det = (3 : Rat)^22 := by
  rw [Matrix.det_of_isUpperTriangular ordered_isUpper, Fin.prod_univ_succ, Fin.prod_univ_succ]
  have h0 : orderedMatrix 0 0 = 1 := ordered_diagonal_value 0
  have h1 : orderedMatrix (0 : Fin 23).succ (0 : Fin 23).succ = 1 :=
    ordered_diagonal_value (0 : Fin 23).succ
  have hTail (i : Fin 22) : orderedMatrix i.succ.succ i.succ.succ = 3 := by
    rw [ordered_diagonal_value]
    exact ite_eq_right (by change ¬ (i.val + 1 + 1 < 2); omega)
  simp only [h0, h1, hTail, one_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

#print axioms upperCheck_true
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
 private theorem ordered_reindex_entry (i j : Fin 24) :
    orderedMatrix i j = originalMatrix (orderEquiv i) (orderEquiv j) := by
  change (entry orderedRows i.val j.val : Rat) =
    (entry rows (orderMap i).val (orderMap j).val : Rat)
  simp only [orderMap, Fin.val_ofNat,
    Nat.mod_eq_of_lt (pivotOrder_value_lt i.val i.isLt),
    Nat.mod_eq_of_lt (pivotOrder_value_lt j.val j.isLt)]
  exact_mod_cast ordered_entry_reindex i.val j.val i.isLt j.isLt

 theorem reindexCheck_true : reindexCheck = true := by
  apply List.all_eq_true.mpr
  intro i _
  apply List.all_eq_true.mpr
  intro j _
  exact decide_eq_true (ordered_reindex_entry i j)

#print axioms reindexCheck_true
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
 -- Retain the rational elimination factors as witnesses for the original Gram matrix.
 private def e6Lower : Matrix (Fin 6) (Fin 6) Rat :=
    !![1, 0, 0, 0, 0, 0;
    0, 1, 0, 0, 0, 0;
    (-1 / 2), (-1 / 2), 1, 0, 0, 0;
    0, 0, -1, 1, 0, 0;
    0, (-1 / 2), (-1 / 2), (-1 / 2), 1, 0;
    (-1 / 2), 0, (-1 / 2), (-1 / 2), (-1 / 2), 1]

 private def e6Upper : Matrix (Fin 6) (Fin 6) Rat :=
    !![2, 0, -1, 0, 0, -1;
    0, 2, -1, 0, -1, 0;
    0, 0, 1, -1, (-1 / 2), (-1 / 2);
    0, 0, 0, 1, (-1 / 2), (-1 / 2);
    0, 0, 0, 0, 1, (-1 / 2);
    0, 0, 0, 0, 0, (3 / 4)]

 private def e6Explicit : Matrix (Fin 6) (Fin 6) Rat :=
    !![2, 0, -1, 0, 0, -1;
    0, 2, -1, 0, -1, 0;
    -1, -1, 2, -1, 0, 0;
    0, 0, -1, 2, 0, 0;
    0, -1, 0, 0, 2, 0;
    -1, 0, 0, 0, 0, 2]

 private theorem e6_boundary : e6Matrix = e6Explicit := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

 set_option maxHeartbeats 2500000 in
 private theorem e6_explicit_lu : e6Explicit = e6Lower * e6Upper := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ, e6Explicit, e6Lower, e6Upper]

 private theorem e6_factorization : e6Matrix = e6Lower * e6Upper :=
  e6_boundary.trans e6_explicit_lu

 private theorem e6_lower_triangular : e6Lower.IsLowerTriangular := by
  intro i j h
  change i < j at h
  fin_cases i <;> fin_cases j <;> first | decide | (simp at h)

 private theorem e6_upper_triangular : e6Upper.IsUpperTriangular := by
  intro i j h
  change j < i at h
  fin_cases i <;> fin_cases j <;> first | decide | (simp at h)

 theorem e6_det : e6Matrix.det = 3 := by
  rw [e6_factorization, Matrix.det_mul,
      Matrix.det_of_isLowerTriangular e6Lower e6_lower_triangular,
      Matrix.det_of_isUpperTriangular e6_upper_triangular]
  norm_num [Fin.prod_univ_succ, e6Lower, e6Upper]

#print axioms e6_factorization
#print axioms e6_det
 def fourBlocks : Matrix (Fin 6 × Fin 4) (Fin 6 × Fin 4) Rat := Matrix.blockDiagonal (fun _ : Fin 4 => e6Matrix)
 theorem fourBlocks_det : fourBlocks.det = (3 : Rat)^4 := by
  rw [fourBlocks, Matrix.det_blockDiagonal]
  simp [e6_det]
#print axioms fourBlocks_det
 def baseMatrix : Matrix (Fin 24) (Fin 24) Rat := fun i j => if i.val / 6 = j.val / 6 then entry g (i.val % 6) (j.val % 6) else 0
 def blockOrder : Fin 24 ≃ (Fin 6 × Fin 4) where
  toFun i := (Fin.ofNat 6 (i.val % 6), Fin.ofNat 4 (i.val / 6))
  invFun i := Fin.ofNat 24 (i.2.val * 6 + i.1.val)
  left_inv := by
    intro i
    apply Fin.ext
    have hi := i.isLt
    have hb : i.val / 6 < 4 := by omega
    have hs : i.val / 6 * 6 + i.val % 6 = i.val := by omega
    simp only [Fin.val_ofNat, Nat.mod_mod, Nat.mod_eq_of_lt hb, hs,
      Nat.mod_eq_of_lt hi]
  right_inv := by
    rintro ⟨r,b⟩
    have hr := r.isLt
    have hb := b.isLt
    have hn : b.val * 6 + r.val < 24 := by omega
    apply Prod.ext <;> apply Fin.ext <;>
      simp only [Fin.val_ofNat, Nat.mod_mod, Nat.mod_eq_of_lt hn] <;> omega

 private theorem blockOrder_row (i : Fin 24) : (blockOrder i).1.val = i.val % 6 := by
  change (i.val % 6) % 6 = i.val % 6
  exact Nat.mod_mod _ _

 private theorem blockOrder_block (i : Fin 24) : (blockOrder i).2.val = i.val / 6 := by
  change (i.val / 6) % 4 = i.val / 6
  have hi := i.isLt
  exact Nat.mod_eq_of_lt (by omega)

 -- The quotient chooses the block; the remainder chooses the E₆ coordinate.
 private theorem base_entry (i j : Fin 24) :
    baseMatrix i j = fourBlocks (blockOrder i) (blockOrder j) := by
  have hBlocks : (blockOrder i).2 = (blockOrder j).2 ↔ i.val / 6 = j.val / 6 := by
    rw [Fin.ext_iff, blockOrder_block, blockOrder_block]
  simp only [baseMatrix, fourBlocks, Matrix.blockDiagonal_apply,
    hBlocks, e6Matrix, blockOrder_row]

 def baseCheck : Bool := (List.finRange 24).all fun i => (List.finRange 24).all fun j => decide (baseMatrix i j = fourBlocks (blockOrder i) (blockOrder j))
 theorem baseCheck_true : baseCheck = true := by
  apply List.all_eq_true.mpr
  intro i _
  apply List.all_eq_true.mpr
  intro j _
  exact decide_eq_true (base_entry i j)

#print axioms baseCheck_true
 theorem base_binding : baseMatrix = Matrix.reindex blockOrder.symm blockOrder.symm fourBlocks := by
  ext i j
  exact base_entry i j

 theorem base_det_full : baseMatrix.det = (3 : Rat)^4 := by
  rw [base_binding, Matrix.det_reindex_self]
  exact fourBlocks_det
#print axioms base_det_full
 def recoveredGram : Matrix (Fin 24) (Fin 24) Rat := fun i j => entry explicitGram i.val j.val

namespace GramBridge

def rowAt (i : Fin 24) : List Int := rows[i.val]?.getD []
def coord (a : List Int) (b : Fin 4) (r : Fin 6) : Int := a[b.val*6+r.val]?.getD 0

theorem rowAt_length (i : Fin 24) : (rowAt i).length = 24 := by
  simp only [rowAt, rows, List.getElem?_map, List.getElem?_range i.isLt, Option.map_some,
    Option.getD_some]
  split
  · simp [glueRow,q]
  · split <;> simp [glueRow,q,unit]

private theorem slice (a : List Int) (h : a.length = 24) (b : Fin 4) :
    (a.drop (6*b.val)).take 6 = List.ofFn (coord a b) := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < 6
  · rw [List.getElem?_take_of_lt hi, List.getElem?_drop, List.getElem?_ofFn, dite_eq_left hi]
    have ha : 6*b.val + i < a.length := by have hb := b.isLt; omega
    have he : 6*b.val + i = b.val*6 + i := by omega
    simp only [coord, ← he, List.getElem?_eq_getElem ha, Option.getD_some]
  · rw [List.getElem?_take_eq_none (Nat.le_of_not_gt hi), List.getElem?_ofFn, dite_eq_right hi]

private theorem dotOfFn (f h : Fin 6 → Int) :
    dot6 (List.ofFn f) (List.ofFn h) = ∑ i : Fin 6, f i*h i := by
  simp [dot6, List.ofFn_succ, Fin.sum_univ_succ, Int.add_assoc]

private theorem g_length : g.length = 6 := by decide
private theorem gRow_length (i : Fin 6) : (g[i.val]?.getD []).length = 6 := by
  fin_cases i <;> decide

private theorem gRow_ofFn (i : Fin 6) :
    g[i.val]?.getD [] = List.ofFn (fun j : Fin 6 => entry g i.val j.val) := by
  apply List.ext_getElem?
  intro j
  by_cases hj : j < 6
  · rw [List.getElem?_ofFn, dite_eq_left hj]
    have hl : j < (g[i.val]?.getD []).length := (gRow_length i).symm ▸ hj
    simp only [entry, List.getElem?_eq_getElem hl, Option.getD_some]
  · rw [List.getElem?_ofFn, dite_eq_right hj]
    exact List.getElem?_eq_none (by rw [gRow_length]; omega)

private theorem g_ofFn : g = List.ofFn (fun i : Fin 6 => g[i.val]?.getD []) := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < 6
  · have he : i < g.length := g_length.symm ▸ hi
    simp only [List.getElem?_ofFn, dite_eq_left hi, List.getElem?_eq_getElem he, Option.getD_some]
  · rw [List.getElem?_ofFn, dite_eq_right hi]
    exact List.getElem?_eq_none (by rw [g_length]; omega)

private theorem fourFold (f : Nat → Int) :
    (List.range 4).foldl (fun a i => a + f i) 0 = ∑ i : Fin 4, f i.val := by
  change ([0,1,2,3] : List Nat).foldl (fun a i => a + f i) 0 = _
  simp [Fin.sum_univ_succ, Int.add_assoc]

theorem pair_sum (a d : List Int) (ha : a.length = 24) (hd : d.length = 24) :
    pair24 a d =
      ∑ b : Fin 4, ∑ r : Fin 6, ∑ s : Fin 6,
        coord a b r * entry g r.val s.val * coord d b s := by
  unfold pair24
  rw [fourFold]
  apply Finset.sum_congr rfl
  intro b _
  rw [slice a ha b, slice d hd b]
  have hmap : g.map (dot6 (List.ofFn (coord d b))) =
      List.ofFn (fun i : Fin 6 => dot6 (List.ofFn (coord d b)) (g[i.val]?.getD [])) := by
    conv => lhs; rw [g_ofFn]
    rw [List.map_ofFn]
    rfl
  rw [hmap, dotOfFn]
  apply Finset.sum_congr rfl
  intro r _
  rw [gRow_ofFn, dotOfFn, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  ring

#print axioms pair_sum

private theorem row_reindex (i : Fin 24) (p : Fin 6 × Fin 4) :
    originalMatrix i (blockOrder.symm p) = (coord (rowAt i) p.2 p.1 : Rat) := by
  have h : p.2.val * 6 + p.1.val < 24 := by
    have hr := p.1.isLt
    have hb := p.2.isLt
    omega
  change (entry rows i.val ((p.2.val * 6 + p.1.val) % 24) : Rat) = _
  rw [Nat.mod_eq_of_lt h]
  rfl

private theorem base_reindex (p q : Fin 6 × Fin 4) :
    baseMatrix (blockOrder.symm p) (blockOrder.symm q) =
      if p.2 = q.2 then e6Matrix p.1 q.1 else 0 := by
  rw [base_binding]
  change fourBlocks (blockOrder (blockOrder.symm p)) (blockOrder (blockOrder.symm q)) = _
  simp only [Equiv.apply_symm_apply, fourBlocks, Matrix.blockDiagonal_apply]

private theorem row_product (i : Fin 24) (p : Fin 6 × Fin 4) :
    (originalMatrix * baseMatrix) i (blockOrder.symm p) =
      ∑ r : Fin 6, (coord (rowAt i) p.2 r : Rat) * e6Matrix r p.1 := by
  rw [Matrix.mul_apply]
  calc
    _ = ∑ q : Fin 6 × Fin 4,
          originalMatrix i (blockOrder.symm q) *
            baseMatrix (blockOrder.symm q) (blockOrder.symm p) := by
          apply Fintype.sum_equiv blockOrder
          intro k
          simp only [Equiv.symm_apply_apply]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro r _
      simp [row_reindex, base_reindex, mul_ite]

theorem matrix_pairing (i j : Fin 24) :
    (originalMatrix * baseMatrix * originalMatrix.transpose) i j =
      (pair24 (rowAt i) (rowAt j) : Rat) := by
  rw [Matrix.mul_apply, pair_sum _ _ (rowAt_length i) (rowAt_length j)]
  push_cast
  calc
    _ = ∑ p : Fin 6 × Fin 4,
          (originalMatrix * baseMatrix) i (blockOrder.symm p) *
            originalMatrix j (blockOrder.symm p) := by
          apply Fintype.sum_equiv blockOrder
          intro k
          simp only [Equiv.symm_apply_apply, Matrix.transpose_apply]
    _ = _ := by
      rw [Fintype.sum_prod_type_right]
      apply Finset.sum_congr rfl
      intro b _
      simp only [row_product, row_reindex, Finset.sum_mul, e6Matrix]
      exact Finset.sum_comm

#print axioms matrix_pairing

private theorem rows_len : rows.length = 24 := by simp [rows]

private theorem rowAt_mem (i : Fin 24) : rowAt i ∈ rows := by
  have h : i.val < rows.length := rows_len.symm ▸ i.isLt
  rw [rowAt, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h

private theorem gram_entry_pair (i j : Fin 24) :
    entry gram24 i.val j.val = pair24 (rowAt i) (rowAt j) / 9 := by
  have hi : i.val < rows.length := rows_len.symm ▸ i.isLt
  have hj : j.val < rows.length := rows_len.symm ▸ j.isLt
  simp only [entry, gram24, rowAt, List.getElem?_map, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some]

private theorem pairing_scale (i j : Fin 24) :
    ((pair24 (rowAt i) (rowAt j) / 9 : Int) : Rat) =
      (1 / 9 : Rat) * (pair24 (rowAt i) (rowAt j) : Rat) := by
  have hm : pair24 (rowAt i) (rowAt j) % 9 = 0 :=
    beq_iff_eq.mp (List.all_eq_true.mp
      (List.all_eq_true.mp integral_gram _ (rowAt_mem i)) _ (rowAt_mem j))
  have hd : (9 : Int) ∣ pair24 (rowAt i) (rowAt j) :=
    Int.dvd_iff_emod_eq_zero.mpr hm
  have hc : ((pair24 (rowAt i) (rowAt j) / 9 : Int) : Rat) * 9 =
      (pair24 (rowAt i) (rowAt j) : Rat) := by
    exact_mod_cast Int.ediv_mul_cancel hd
  linarith

theorem affine_entry (i j : Fin 24) :
    recoveredGram i j = ((1 / 9 : Rat) • (originalMatrix * baseMatrix * originalMatrix.transpose)) i j := by
  change (entry explicitGram i.val j.val : Rat) =
    (1 / 9 : Rat) * (originalMatrix * baseMatrix * originalMatrix.transpose) i j
  rw [original_gram_binding, gram_entry_pair, matrix_pairing]
  exact pairing_scale i j

#print axioms affine_entry

end GramBridge

 def affineCheck : Bool := (List.finRange 24).all fun i => (List.finRange 24).all fun j => decide (recoveredGram i j = ((1 / 9 : Rat) • (originalMatrix * baseMatrix * originalMatrix.transpose)) i j)
 theorem affineCheck_true : affineCheck = true := by
  apply List.all_eq_true.mpr
  intro i _
  apply List.all_eq_true.mpr
  intro j _
  exact decide_eq_true (GramBridge.affine_entry i j)

 theorem affine_binding : recoveredGram = (1 / 9 : Rat) • (originalMatrix * baseMatrix * originalMatrix.transpose) := by
  ext i j
  exact GramBridge.affine_entry i j

#print axioms affineCheck_true
#print axioms affine_binding
 theorem recovered_gram_det : recoveredGram.det = 1 := by
  rw [affine_binding, Matrix.det_smul, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, original_det, base_det_full]
  norm_num
 theorem original_gram_det : Matrix.det (fun i j : Fin 24 => (entry gram24 i.val j.val : Rat)) = 1 := by
  rw [← original_gram_binding]
  exact recovered_gram_det
#print axioms original_gram_det
end SignalY.NiemeierGlue