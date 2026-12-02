import SignalY.NiemeierInverse
set_option maxHeartbeats 400000
set_option maxRecDepth 8192
namespace SignalY.NiemeierGlue
theorem all_inverse_rows : (List.range 24).all checkRow = true := by
  change (checkRow 0 && checkRow 1 && checkRow 2 && checkRow 3 && checkRow 4 && checkRow 5 && checkRow 6 && checkRow 7 && checkRow 8 && checkRow 9 && checkRow 10 && checkRow 11 && checkRow 12 && checkRow 13 && checkRow 14 && checkRow 15 && checkRow 16 && checkRow 17 && checkRow 18 && checkRow 19 && checkRow 20 && checkRow 21 && checkRow 22 && checkRow 23) = true
  rw [inverse_row_0, inverse_row_1, inverse_row_2, inverse_row_3, inverse_row_4, inverse_row_5, inverse_row_6, inverse_row_7, inverse_row_8, inverse_row_9, inverse_row_10, inverse_row_11, inverse_row_12, inverse_row_13, inverse_row_14, inverse_row_15, inverse_row_16, inverse_row_17, inverse_row_18, inverse_row_19, inverse_row_20, inverse_row_21, inverse_row_22, inverse_row_23]
  <;> rfl
theorem all_gram_rows : gram24 = explicitGram := by
  decide
end SignalY.NiemeierGlue
#print axioms SignalY.NiemeierGlue.all_inverse_rows
#print axioms SignalY.NiemeierGlue.all_gram_rows
