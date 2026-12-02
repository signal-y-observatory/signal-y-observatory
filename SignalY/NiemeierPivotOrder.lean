import SignalY.NiemeierPivotRecovery
namespace SignalY.NiemeierGlue
 def pivotOrder : List Nat := [0,6,1,2,3,4,5,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23]
 def orderedRows : List (List Int) := pivotOrder.map fun i => pivotOrder.map fun j => entry rows i j
 theorem pivotOrder_complete : pivotOrder.mergeSort = List.range 24 := by native_decide
 theorem ordered_upper : (List.range 24).all (fun i => (List.range i).all (fun j => entry orderedRows i j == 0)) = true := by native_decide
 theorem ordered_diagonal : (List.range 24).map (fun i => entry orderedRows i i) = [1,1] ++ List.replicate 22 3 := by native_decide
 theorem ordered_pivot_product : ((List.range 24).map (fun i => entry orderedRows i i)).foldl (· * ·) 1 = (3:Int)^22 := by native_decide
end SignalY.NiemeierGlue