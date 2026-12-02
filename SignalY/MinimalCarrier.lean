import SignalY.CarrierCompression
namespace SignalY.MinimalCarrier
open SignalY.CarrierCompression
 theorem select_le (z best : Nat) (xs : List Nat) : xs.foldl (fun b n => if z < 3^n then min b n else b) best <= best := by
  induction xs generalizing best with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    simp only [List.foldl_cons]
    apply Nat.le_trans (ih _)
    split
    · exact Nat.min_le_left _ _
    · exact Nat.le_refl _
 theorem select_member (z best m : Nat) (xs : List Nat) (hm : m ∈ xs) (h : z < 3^m) : xs.foldl (fun b n => if z < 3^n then min b n else b) best <= m := by
  induction xs generalizing best with
  | nil => simp at hm
  | cons a xs ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hm with he | ht
    · subst a
      rw [if_pos h]
      exact Nat.le_trans (select_le z _ xs) (Nat.min_le_right _ _)
    · exact ih _ ht
 theorem minimal (z m : Nat) (h : z < 3^m) : minimalWidth z <= m := by
  unfold minimalWidth
  by_cases hm : m < z+2
  · exact select_member z _ m _ (List.mem_range.mpr hm) h
  · exact Nat.le_trans (select_le z _ _) (by omega)
end SignalY.MinimalCarrier