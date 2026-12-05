import SignalY.NiemeierPivotRecovery
namespace SignalY.NiemeierGlue
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
 def pivotOrder : List Nat := [0,6,1,2,3,4,5,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23]
 def orderedRows : List (List Int) := pivotOrder.map fun i => pivotOrder.map fun j => entry rows i j
 theorem pivotOrder_complete : pivotOrder.mergeSort = List.range 24 := by
  have hp : pivotOrder.Perm (List.range 24) := by
    change pivotOrder.Perm [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23]
    exact (List.perm_middle (a := 6) (l₁ := [1,2,3,4,5])
      (l₂ := [7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23])).symm.cons 0
  apply List.Perm.eq_of_pairwise (le := fun a b : Nat => a ≤ b)
  · intro a b _ _ hab hba
    exact Nat.le_antisymm hab hba
  · have h := List.pairwise_mergeSort (le := fun a b : Nat => decide (a ≤ b))
       (by intro a b c hab hbc; exact decide_eq_true (Nat.le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
       (by intro a b; simp [Nat.le_total]) pivotOrder
    exact h.imp (fun h => of_decide_eq_true h)
  · exact List.pairwise_le_range
  · exact (List.mergeSort_perm _ _).trans hp
 theorem ordered_upper : (List.range 24).all (fun i => (List.range i).all (fun j => entry orderedRows i j == 0)) = true := by rfl
 theorem ordered_diagonal : (List.range 24).map (fun i => entry orderedRows i i) = [1,1] ++ List.replicate 22 3 := by rfl
 -- The product follows from the retained diagonal, one factor at a time.
 private theorem fold_constant_pivots (n : Nat) (acc pivot : Int) :
    (List.replicate n pivot).foldl (· * ·) acc = acc * pivot ^ n := by
  induction n generalizing acc with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.foldl_cons, ih, Int.pow_succ]
    simp only [Int.mul_assoc]
    rw [Int.mul_comm pivot (pivot ^ n)]

 theorem ordered_pivot_product :
    ((List.range 24).map (fun i => entry orderedRows i i)).foldl (· * ·) 1 = (3:Int)^22 := by
  rw [ordered_diagonal]
  simp only [List.cons_append, List.nil_append, List.foldl_cons, Int.one_mul, fold_constant_pivots]
#print axioms pivotOrder_complete
#print axioms ordered_upper
#print axioms ordered_diagonal
#print axioms ordered_pivot_product

theorem ordered_entry_below_zero (i j : Nat) (hi : i < 24) (hji : j < i) :
    entry orderedRows i j = 0 :=
  beq_iff_eq.mp (List.all_eq_true.mp
    (List.all_eq_true.mp ordered_upper i (List.mem_range.mpr hi))
    j (List.mem_range.mpr hji))

private theorem diagonal_list_entry (i : Nat) (hi : i < 24) :
    ([1,1] ++ List.replicate 22 (3:Int))[i]? = some (if i < 2 then 1 else 3) := by
  by_cases h : i < 2
  · have he : i = 0 ∨ i = 1 := by omega
    rcases he with rfl | rfl <;> rfl
  · have hs : ([1,1] : List Int).length ≤ i := by simp; omega
    rw [List.getElem?_append_right hs]
    have ht : i - ([1,1] : List Int).length < 22 := by simp; omega
    rw [List.getElem?_replicate_of_lt ht, ite_eq_right h]

theorem ordered_diag_entry (i : Nat) (hi : i < 24) :
    entry orderedRows i i = if i < 2 then 1 else 3 := by
  have h := congrArg (fun l : List Int => l[i]?) ordered_diagonal
  simp only [List.getElem?_map, List.getElem?_range hi, Option.map_some] at h
  exact Option.some.inj (h.trans (diagonal_list_entry i hi))

#print axioms ordered_entry_below_zero
#print axioms ordered_diag_entry

theorem pivotOrder_value_lt (i : Nat) (hi : i < 24) :
    (pivotOrder[i]?.getD 0) < 24 := by
  have hli : i < pivotOrder.length := by
    have hlen : pivotOrder.length = 24 := by
      have h := congrArg List.length pivotOrder_complete
      simpa only [List.length_mergeSort, List.length_range] using h
    rw [hlen]
    exact hi
  rw [List.getElem?_eq_getElem hli, Option.getD_some]
  apply List.mem_range.mp
  rw [← pivotOrder_complete]
  exact List.mem_mergeSort.mpr (List.getElem_mem hli)

theorem ordered_entry_reindex (i j : Nat) (hi : i < 24) (hj : j < 24) :
    entry orderedRows i j =
      entry rows (pivotOrder[i]?.getD 0) (pivotOrder[j]?.getD 0) := by
  have hl : pivotOrder.length = 24 := by
    have h := congrArg List.length pivotOrder_complete
    simpa only [List.length_mergeSort, List.length_range] using h
  have hi' : i < pivotOrder.length := hl ▸ hi
  have hj' : j < pivotOrder.length := hl ▸ hj
  simp only [entry, orderedRows, List.getElem?_map, List.getElem?_eq_getElem hi',
    List.getElem?_eq_getElem hj', Option.map_some, Option.getD_some]

#print axioms ordered_entry_reindex
#print axioms pivotOrder_value_lt
end SignalY.NiemeierGlue
