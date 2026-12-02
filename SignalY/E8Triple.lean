import SignalY.E8Construction
namespace SignalY.Construction
open SignalY.AffineEuclideanRecovery EuclideanFamilies
def E8Triple (xs : List (List Int)) : Prop :=
  xs.length = 3 ∧ ∀ x ∈ xs, ∃ a b c d e f g j : Int, x = [a,b,c,d,e,f,g,j] ∧ E8 x
theorem e8_triple_span (xs : List (List Int)) (h : E8Triple xs) :
    (xs.map e8Coefficients).map e8Synthesis = xs :=
  e8_blocks_span xs h.2
theorem e8_triple_rank (xs : List (List Int)) (h : E8Triple xs) :
    (xs.map e8Coefficients).flatten.length = 24 := by
  have aux : ∀ ys : List (List Int), (ys.map e8Coefficients).flatten.length = 8*ys.length := by
    intro ys
    induction ys with
    | nil => rfl
    | cons y ys ih => simp [List.flatten,e8_coeff_length,ih]; omega
  rw [aux,h.1]
#print axioms e8_triple_span
#print axioms e8_triple_rank
end SignalY.Construction
