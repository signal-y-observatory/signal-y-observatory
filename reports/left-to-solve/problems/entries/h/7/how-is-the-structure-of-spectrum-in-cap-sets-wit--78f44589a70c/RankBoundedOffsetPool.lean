import QuotientOffsetPool

/-! Only low rank preimages containing the projection kernel are needed
for the zero, collision, and two-list bounds. -/

open Module
open scoped Classical
namespace RankBoundedOffsetPool
open QuotientOffsetPool (preimage_rank pool)

variable {K E F : Type*} [Field K] [AddCommGroup E] [Module K E]
  [FiniteDimensional K E] [AddCommGroup F] [Module K F] [FiniteDimensional K F]

theorem pool_bounds (π : E →ₗ[K] F) (S : Finset E) (L r : ℕ) (hr : 1 ≤ r)
    (hs : ∀ U : Submodule K E, LinearMap.ker π ≤ U →
      finrank K U ≤ r + finrank K (LinearMap.ker π) →
      (S.filter (· ∈ U)).card ≤ finrank K U * L) :
    let h := finrank K (LinearMap.ker π)
    S.card - h * L ≤ ((h + 1) * L) * (pool π S).card ∧
      ∀ W : Submodule K F, finrank K W ≤ r →
        ((pool π S).filter (· ∈ W)).card ≤ (finrank K W + h) * L := by
  let h := finrank K (LinearMap.ker π)
  change S.card - h * L ≤ ((h + 1) * L) * (pool π S).card ∧ _
  have hpre (W : Submodule K F) (hW : finrank K W ≤ r) :
      (S.filter fun x => π x ∈ W).card ≤ (finrank K W + h) * L := by
    have hker : LinearMap.ker π ≤ W.comap π := by
      intro x hx
      change π x ∈ W
      rw [LinearMap.mem_ker.mp hx]
      exact W.zero_mem
    have hdim := preimage_rank π W
    exact (hs (W.comap π) hker (hdim.trans (Nat.add_le_add_right hW _))).trans
      (Nat.mul_le_mul_right L hdim)
  have hz : (S.filter fun x => π x = 0).card ≤ h * L :=
    hs (LinearMap.ker π) le_rfl (Nat.le_add_left _ _)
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
        have hrank : finrank K W ≤ 1 := by
          exact (finrank_span_singleton ((Finset.mem_erase.mp hyp).1)).le
        have hsub : T.filter (fun x => π x = y) ⊆ S.filter (fun x => π x ∈ W) := by
          intro x hx
          obtain ⟨hm, he⟩ := Finset.mem_filter.mp hx
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm).1, he.symm ▸ hy⟩
        exact (Finset.card_le_card hsub).trans ((hpre W (hrank.trans hr)).trans
          (Nat.mul_le_mul_right L (by omega))))
    exact (show S.card - h * L ≤ T.card by omega).trans hc
  · intro W hW
    have hsub : (pool π S).filter (· ∈ W) ⊆ (S.filter fun x => π x ∈ W).image π := by
      intro y hy
      obtain ⟨hm, hW⟩ := Finset.mem_filter.mp hy
      obtain ⟨x, hx, he⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hm).2
      exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, he ▸ hW⟩, he⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (hpre W hW))

/-- The sampler only tests quotient spaces of rank at most d+d. -/
theorem quotient_for_draws (H : Submodule K E) (S : Finset E) (L d : ℕ) (hd : 0 < d)
    (hs : ∀ U : Submodule K E, H ≤ U → finrank K U ≤ d + d + finrank K H →
      (S.filter (· ∈ U)).card ≤ finrank K U * L) :
    let h := finrank K H
    S.card - h * L ≤ ((h + 1) * L) * (pool H.mkQ S).card ∧
      ∀ W : Submodule K (E ⧸ H), finrank K W ≤ d + d →
        ((pool H.mkQ S).filter (· ∈ W)).card ≤ (d + d + h) * L := by
  have hlocal : ∀ U : Submodule K E, LinearMap.ker H.mkQ ≤ U →
      finrank K U ≤ d + d + finrank K (LinearMap.ker H.mkQ) →
      (S.filter (· ∈ U)).card ≤ finrank K U * L := by
    intro U hHU hU
    have he := congrArg (fun S : Submodule K E => finrank K S) (Submodule.ker_mkQ H)
    exact hs U (by simpa only [Submodule.ker_mkQ] using hHU)
      (by rw [he] at hU; exact hU)
  have hb := pool_bounds H.mkQ S L (d + d) (by omega) hlocal
  dsimp only at hb ⊢
  rw [Submodule.ker_mkQ] at hb
  exact ⟨hb.1, fun W hW => (hb.2 W hW).trans
    (Nat.mul_le_mul_right L (Nat.add_le_add_right hW _))⟩

#print axioms quotient_for_draws
end RankBoundedOffsetPool
