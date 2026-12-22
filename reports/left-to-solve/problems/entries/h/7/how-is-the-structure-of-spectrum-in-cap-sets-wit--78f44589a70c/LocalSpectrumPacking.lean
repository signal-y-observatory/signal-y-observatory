import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Units.Equiv

/-! The label count in the small-subspace part of Bateman–Katz Theorem 7.1
is a packing count: label plus offset stays in the same subspace, and
disjoint pieces cannot spend the same spectrum point twice. This proves
the handoff from the spectrum bound, not that bound or piece existence. -/

open Module
open scoped BigOperators Classical

namespace LocalSpectrumPacking

variable {K X : Type*} [Field K] [AddCommGroup X] [Module K X]

/-- Each label in a subspace containing the offset directions contributes
its entire piece to the spectrum in that subspace. -/
theorem packed_count (H W : Submodule K X) (hHW : H ≤ W)
    (S Δ : Finset X) (U : X → Finset X) (m : ℝ)
    (hin : ∀ i ∈ S, ∀ y ∈ U i, y ∈ H)
    (hsize : ∀ i ∈ S, m ≤ ((U i).card : ℝ))
    (hdis : (S : Set X).PairwiseDisjoint
      (fun i => (U i).map (Equiv.addLeft i).toEmbedding))
    (hΔ : ∀ i ∈ S, (U i).map (Equiv.addLeft i).toEmbedding ⊆ Δ) :
    ((S.filter (· ∈ W)).card : ℝ) * m ≤ ((Δ.filter (· ∈ W)).card : ℝ) := by
  classical
  let T := S.filter (· ∈ W)
  let P (i : X) := (U i).map (Equiv.addLeft i).toEmbedding
  have hTS : T ⊆ S := Finset.filter_subset _ _
  have hdisT : (T : Set X).PairwiseDisjoint P := by
    intro i hi j hj hij
    exact hdis (hTS hi) (hTS hj) hij
  have hsubset : T.biUnion P ⊆ Δ.filter (· ∈ W) := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx
    have hiW : i ∈ W := (Finset.mem_filter.mp hi).2
    have hiS : i ∈ S := hTS hi
    refine Finset.mem_filter.mpr ⟨hΔ i hiS hxi, ?_⟩
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hxi
    change i + y ∈ W
    exact W.add_mem hiW (hHW (hin i hiS y hy))
  change (T.card : ℝ) * m ≤ _
  calc
    (T.card : ℝ) * m = ∑ _ ∈ T, m := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ T, ((P i).card : ℝ) := by
      exact Finset.sum_le_sum fun i hi => by
        simpa only [P, Finset.card_map] using hsize i (hTS hi)
    _ = ((T.biUnion P).card : ℝ) := by
      rw [Finset.card_biUnion hdisT, Nat.cast_sum]
    _ ≤ _ := Nat.cast_le.mpr (Finset.card_le_card hsubset)

/-- A per-rank spectrum cap divided by the minimum piece size supplies
the sparsity multiplier used at the cutoff. The rank limit is explicit. -/
theorem local_sparse_of_spectrum (H : Submodule K X) (S Δ : Finset X)
    (U : X → Finset X) (budget : ℕ) {m cap : ℝ} (hm : 0 < m)
    (hin : ∀ i ∈ S, ∀ y ∈ U i, y ∈ H)
    (hsize : ∀ i ∈ S, m ≤ ((U i).card : ℝ))
    (hdis : (S : Set X).PairwiseDisjoint
      (fun i => (U i).map (Equiv.addLeft i).toEmbedding))
    (hΔ : ∀ i ∈ S, (U i).map (Equiv.addLeft i).toEmbedding ⊆ Δ)
    (hcap : ∀ W : Submodule K X, H ≤ W → finrank K W ≤ budget →
      ((Δ.filter (· ∈ W)).card : ℝ) ≤ (finrank K W : ℝ) * cap) :
    ∀ W : Submodule K X, H ≤ W → finrank K W ≤ budget →
      ((S.filter (· ∈ W)).card : ℝ) ≤ (finrank K W : ℝ) * (cap / m) := by
  intro W hHW hW
  rw [← mul_div_assoc]
  exact (le_div_iff₀ hm).2 <|
    (packed_count H W hHW S Δ U m hin hsize hdis hΔ).trans (hcap W hHW hW)

/-- Use the packing bound with an independently chosen cutoff multiplier.
The inequality between the source constants is explicit; it is not a
whole-space sparsity condition. -/
theorem local_sparse_at_multiplier (H : Submodule K X) (S Δ : Finset X)
    (U : X → Finset X) (budget : ℕ) {m cap L : ℝ} (hm : 0 < m)
    (hscale : cap ≤ L * m)
    (hin : ∀ i ∈ S, ∀ y ∈ U i, y ∈ H)
    (hsize : ∀ i ∈ S, m ≤ ((U i).card : ℝ))
    (hdis : (S : Set X).PairwiseDisjoint
      (fun i => (U i).map (Equiv.addLeft i).toEmbedding))
    (hΔ : ∀ i ∈ S, (U i).map (Equiv.addLeft i).toEmbedding ⊆ Δ)
    (hcap : ∀ W : Submodule K X, H ≤ W → finrank K W ≤ budget →
      ((Δ.filter (· ∈ W)).card : ℝ) ≤ (finrank K W : ℝ) * cap) :
    ∀ W : Submodule K X, H ≤ W → finrank K W ≤ budget →
      ((S.filter (· ∈ W)).card : ℝ) ≤ (finrank K W : ℝ) * L := by
  intro W hHW hW
  exact (local_sparse_of_spectrum H S Δ U budget hm hin hsize hdis hΔ hcap W hHW hW).trans
    (mul_le_mul_of_nonneg_left ((div_le_iff₀ hm).2 hscale) (Nat.cast_nonneg _))

#print axioms local_sparse_at_multiplier
#print axioms packed_count
#print axioms local_sparse_of_spectrum
end LocalSpectrumPacking
