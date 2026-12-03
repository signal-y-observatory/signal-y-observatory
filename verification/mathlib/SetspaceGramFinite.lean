import SetspacePrimitiveEnergy
namespace SignalY.SetspaceGramFinite
open SignalY.SetspacePrimitiveCard SignalY.SetspacePrimitiveVector
open scoped BigOperators
-- Finite Gram lower shape, before passage to the manuscript's integral.
def gram {ι X : Type*} [Fintype X] (P : ι → X → ℝ)
    (weight : X → ℝ) (i j : ι) : ℝ :=
  ∑ x : X, weight x * (P i x * P j x)
theorem gram_symm {ι X : Type*} [Fintype X] (P : ι → X → ℝ)
    (weight : X → ℝ) (i j : ι) :
    gram P weight i j = gram P weight j i := by
  unfold gram
  apply Finset.sum_congr rfl
  intro x _
  ring
theorem square_nonneg {ι X : Type*} [Fintype ι] [Fintype X]
    (P : ι → X → ℝ) (weight : X → ℝ) (c : ι → ℝ)
    (hw : ∀ x, 0 ≤ weight x) :
    0 ≤ ∑ x : X, weight x * (∑ i : ι, c i * P i x)^2 := by
  exact Finset.sum_nonneg (fun x _ => mul_nonneg (hw x) (sq_nonneg _))
#print axioms gram_symm
#print axioms square_nonneg
end SignalY.SetspaceGramFinite
