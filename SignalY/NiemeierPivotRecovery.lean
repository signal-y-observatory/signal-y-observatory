import SignalY.NiemeierIdentity
namespace SignalY.NiemeierGlue
set_option maxRecDepth 8192
set_option maxHeartbeats 0
 def pivotCheck : Bool := (List.range 24).all fun i => (List.range 24).all fun j => if i = j then entry rows i j == (if i = 0 || i = 6 then 1 else 3) else if i = 0 || i = 6 then (if j = 0 || j = 6 then entry rows i j == 0 else true) else entry rows i j == 0
 theorem pivotCheck_true : pivotCheck = true := by rfl
 theorem original_gram_binding : explicitGram = gram24 := by rfl
#print axioms pivotCheck_true
#print axioms original_gram_binding
end SignalY.NiemeierGlue