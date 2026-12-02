import SignalY
open SignalY.Recovery
namespace GlueAudit
def wt (a b : Fin 3) : Nat :=
  (if tetra a b 0 = 0 then 0 else 1) +
  (if tetra a b 1 = 0 then 0 else 1) +
  (if tetra a b 2 = 0 then 0 else 1) +
  (if tetra a b 3 = 0 then 0 else 1)
theorem weight_three : ∀ a b : Fin 3, (a ≠ 0 ∨ b ≠ 0) → wt a b = 3 := by decide
theorem a2_glue_even : ∀ a b : Fin 3, (2 * wt a b) % 6 = 0 := by decide
theorem e6_glue_even : ∀ a b : Fin 3, (4 * wt a b) % 6 = 0 := by decide
theorem index_det : 3^4 = 9^2 := by decide
#print axioms weight_three
#print axioms a2_glue_even
#print axioms e6_glue_even
#print axioms index_det
end GlueAudit
