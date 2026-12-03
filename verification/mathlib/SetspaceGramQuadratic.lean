import SetspaceGramFinite
namespace SignalY.SetspaceGramQuadratic
open SignalY.SetspaceGramFinite
theorem quadratic_recover {ι X : Type*} [Fintype ι] [Fintype X]
    (P : ι → X → ℝ) (w : X → ℝ) (c : ι → ℝ) :
    (∑ i : ι, ∑ j : ι, c i * gram P w i j * c j) =
      ∑ x : X, w x * (∑ i : ι, c i * P i x)^2 := by
  classical
  unfold gram
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset ι)) (t := (Finset.univ : Finset X))]
  apply Finset.sum_congr rfl
  intro x _
  rw [pow_two, Finset.mul_sum]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring
theorem gram_psd {ι X : Type*} [Fintype ι] [Fintype X]
    (P : ι → X → ℝ) (w : X → ℝ) (c : ι → ℝ)
    (hw : ∀ x, 0 ≤ w x) :
    0 ≤ ∑ i : ι, ∑ j : ι, c i * gram P w i j * c j := by
  rw [quadratic_recover]
  exact square_nonneg P w c hw
#print axioms quadratic_recover
#print axioms gram_psd
end SignalY.SetspaceGramQuadratic
