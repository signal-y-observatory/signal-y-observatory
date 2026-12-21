import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.Quotient.Basic

/-! Transfer an ambient linear-subspace sparsity bound to a distinct,
nonzero quotient draw pool. The kernel dimension is charged explicitly. -/

open Module
open scoped Classical
namespace QuotientOffsetPool

variable {K E F : Type*} [Field K] [AddCommGroup E] [Module K E]
  [FiniteDimensional K E] [AddCommGroup F] [Module K F] [FiniteDimensional K F]

theorem preimage_rank (π : E →ₗ[K] F) (W : Submodule K F) :
    finrank K (W.comap π) ≤ finrank K W + finrank K (LinearMap.ker π) := by
  let U := W.comap π
  let f : U →ₗ[K] F := π.comp U.subtype
  have hk : LinearMap.ker π ≤ U := by
    intro x hx
    change π x ∈ W
    rw [LinearMap.mem_ker.mp hx]
    exact W.zero_mem
  have hker : finrank K (LinearMap.ker f) = finrank K (LinearMap.ker π) := by
    dsimp [f]
    rw [LinearMap.ker_comp]
    exact (Submodule.comapSubtypeEquivOfLe hk).finrank_eq
  have hr : LinearMap.range f ≤ W := by
    rintro _ ⟨x, rfl⟩
    exact x.property
  exact (f.finrank_range_add_finrank_ker.symm).le.trans
    (add_le_add (Submodule.finrank_mono hr) hker.le)

noncomputable def pool (π : E →ₗ[K] F) (S : Finset E) : Finset F :=
  (S.image π).erase 0

theorem pool_bounds (π : E →ₗ[K] F) (S : Finset E) (L : ℕ)
    (hs : ∀ U : Submodule K E, (S.filter (· ∈ U)).card ≤ finrank K U * L) :
    let h := finrank K (LinearMap.ker π)
    S.card - h * L ≤ ((h + 1) * L) * (pool π S).card ∧
      ∀ W : Submodule K F,
        ((pool π S).filter (· ∈ W)).card ≤ (finrank K W + h) * L := by
  let h := finrank K (LinearMap.ker π)
  change S.card - h * L ≤ ((h + 1) * L) * (pool π S).card ∧ _
  have hpre (W : Submodule K F) :
      (S.filter fun x => π x ∈ W).card ≤ (finrank K W + h) * L :=
    (hs (W.comap π)).trans (Nat.mul_le_mul_right L (preimage_rank π W))
  have hz : (S.filter fun x => π x = 0).card ≤ h * L := hs (LinearMap.ker π)
  let T := S.filter fun x => π x ≠ 0
  have hsplit : T.card + (S.filter fun x => π x = 0).card = S.card := by
    simpa [T, Nat.add_comm] using S.card_filter_add_card_filter_not (fun x => π x = 0)
  constructor
  · have hmap : ∀ x ∈ T, π x ∈ pool π S := by
      intro x hx
      obtain ⟨hm, hn⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_erase.mpr ⟨hn, Finset.mem_image_of_mem _ hm⟩
    have hc := Finset.card_le_mul_card_image_of_maps_to hmap ((h + 1) * L)
      (fun y hyp => by
        let W : Submodule K F := K ∙ y
        have hy : y ∈ W := Submodule.subset_span (by simp)
        have hr : finrank K W ≤ 1 := by
          exact (finrank_span_singleton ((Finset.mem_erase.mp hyp).1)).le
        have hsub : T.filter (fun x => π x = y) ⊆ S.filter (fun x => π x ∈ W) := by
          intro x hx
          obtain ⟨hm, he⟩ := Finset.mem_filter.mp hx
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm).1, he.symm ▸ hy⟩
        exact (Finset.card_le_card hsub).trans ((hpre W).trans
          (Nat.mul_le_mul_right L (by omega))))
    exact (show S.card - h * L ≤ T.card by omega).trans hc
  · intro W
    have hsub : (pool π S).filter (· ∈ W) ⊆ (S.filter fun x => π x ∈ W).image π := by
      intro y hy
      obtain ⟨hm, hW⟩ := Finset.mem_filter.mp hy
      obtain ⟨x, hx, he⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hm).2
      exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, he ▸ hW⟩, he⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (hpre W))

/-- The two-list sampler uses the dimension budget d+d in the quotient. -/
theorem quotient_for_draws (H : Submodule K E) (S : Finset E) (L d : ℕ)
    (hs : ∀ U : Submodule K E, (S.filter (· ∈ U)).card ≤ finrank K U * L) :
    let h := finrank K H
    S.card - h * L ≤ ((h + 1) * L) * (pool H.mkQ S).card ∧
      ∀ W : Submodule K (E ⧸ H), finrank K W ≤ d + d →
        ((pool H.mkQ S).filter (· ∈ W)).card ≤ (d + d + h) * L := by
  have hb := pool_bounds H.mkQ S L hs
  dsimp only at hb ⊢
  rw [Submodule.ker_mkQ] at hb
  exact ⟨hb.1, fun W hW => (hb.2 W).trans
    (Nat.mul_le_mul_right L (Nat.add_le_add_right hW _))⟩

#print axioms preimage_rank
#print axioms pool_bounds
#print axioms quotient_for_draws
end QuotientOffsetPool
