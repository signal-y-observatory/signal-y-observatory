import SignalY.NiemeierIdentity
namespace SignalY.NiemeierGlue
 def pivotCheck : Bool := (List.range 24).all fun i => (List.range 24).all fun j => if i = j then entry rows i j == (if i = 0 || i = 6 then 1 else 3) else if i = 0 || i = 6 then (if j = 0 || j = 6 then entry rows i j == 0 else true) else entry rows i j == 0
 theorem pivotCheck_true : pivotCheck = true := by native_decide
 theorem original_gram_binding : explicitGram = gram24 := by native_decide
#print axioms pivotCheck_true
#print axioms original_gram_binding
end SignalY.NiemeierGlue