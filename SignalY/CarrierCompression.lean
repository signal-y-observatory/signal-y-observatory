import SignalY.CarrierCapacity
namespace SignalY.CarrierCompression
open SignalY.Recovery SignalY.ExtendedCarrier SignalY.CarrierCapacity
 def minimalWidth (z : Nat) : Nat := (List.range (z+2)).foldl (fun best n => if z < 3^n then min best n else best) (z+1)
 theorem select_bound (z best : Nat) (xs : List Nat) (h : z < 3^best) : z < 3^(xs.foldl (fun b n => if z < 3^n then min b n else b) best) := by
  induction xs generalizing best with
  | nil => exact h
  | cons a xs ih =>
    simp only [List.foldl_cons]
    apply ih
    split
    · rename_i ha
      by_cases hb : best <= a
      · rwa [Nat.min_eq_left hb]
      · rw [Nat.min_eq_right (by omega)]
        exact ha
    · exact h
 theorem compressed_bound (z : Nat) : z < 3^(minimalWidth z) := select_bound z _ _ (sufficient_width z)
 theorem compressed_identity (z : Nat) : encode (minimalWidth z) (carrier (minimalWidth z) z) = z := carrier_value _ _ (compressed_bound z)
end SignalY.CarrierCompression