import PopularityScale
import SmallDifferenceSpan
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Bound the original popular difference pool by rank-local spectrum
sparsity, without replacing the retained affine cover or enlarging the
sparsity hypothesis to all subspaces. -/
namespace PopularPoolRankBound

open Finset Module
open scoped Pointwise
open Classical

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
  [Module.Finite F V] [DecidableEq V]

theorem differences_eq_sub (T : Finset V) :
    RestrictedGraphPaths.differences T = T - T := by
  ext q
  simp only [RestrictedGraphPaths.differences, mem_image, mem_product, mem_sub]
  constructor
  · rintro ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
    exact ⟨x,hx,y,hy,rfl⟩
  · rintro ⟨x,hx,y,hy,rfl⟩
    exact ⟨(x,y),⟨hx,hy⟩,rfl⟩

/-- Each original translate lies in the span of its offsets and center.
Only subspaces of rank at most the supplied limit are counted. -/
theorem translate_cover_bound (Delta B T X D : Finset V)
    {p U cap limit : ℕ} (hB : B.Nonempty) (hsub : B ⊆ Delta)
    (hD : D ⊆ B)
    (hcover : D ⊆ X.biUnion (fun x => SpectrumPieceExtraction.shift x T))
    (hmass : B.card ≤ 2*p*D.card)
    (hcenters : X.card*T.card ≤ 2*p*B.card)
    (hrank : finrank F (Submodule.span F (T : Set V)) < U)
    (hlimit : U ≤ limit)
    (hsparse : ∀ W : Submodule F V, finrank F W ≤ limit →
      (Delta.filter (fun x => x ∈ W)).card ≤ cap * finrank F W) :
    T.card ≤ 4*p^2*U*cap := by
  classical
  let cover (x : V) := D ∩ SpectrumPieceExtraction.shift x T
  have hslice (x : V) : (cover x).card ≤ U*cap := by
    let H := Submodule.span F (T : Set V)
    let W := H ⊔ Submodule.span F ({x} : Set V)
    have hsingle : finrank F (Submodule.span F ({x} : Set V)) ≤ 1 := by
      simpa using (finrank_span_le_card (R := F) ({x} : Set V))
    have hW : finrank F W ≤ U := by
      have hs := Submodule.finrank_add_le_finrank_add_finrank H (Submodule.span F ({x} : Set V))
      change finrank F H < U at hrank
      change finrank F W ≤ finrank F H + finrank F (Submodule.span F ({x} : Set V)) at hs
      omega
    have hmem : cover x ⊆ Delta.filter (fun y => y ∈ W) := by
      intro y hy
      obtain ⟨hyD, hyt⟩ := mem_inter.mp hy
      refine mem_filter.mpr ⟨hsub (hD hyD),?_⟩
      obtain ⟨q,hq,hqy⟩ := mem_map.mp hyt
      have hqH : q ∈ H := Submodule.subset_span hq
      have hxW : x ∈ W := (show Submodule.span F ({x} : Set V) ≤ W from le_sup_right)
        (Submodule.subset_span (by simp))
      have hqW : q ∈ W := (show H ≤ W from le_sup_left) hqH
      change x+q = y at hqy
      rw [← hqy]
      exact W.add_mem hxW hqW
    calc
      _ ≤ (Delta.filter (fun y => y ∈ W)).card := card_le_card hmem
      _ ≤ cap * finrank F W := hsparse W (hW.trans hlimit)
      _ ≤ U*cap := by rw [Nat.mul_comm U cap]; exact Nat.mul_le_mul_left cap hW
  have hcover' : D ⊆ X.biUnion cover := by
    intro y hy
    obtain ⟨x,hx,hyx⟩ := mem_biUnion.mp (hcover hy)
    exact mem_biUnion.mpr ⟨x,hx,mem_inter.mpr ⟨hy,hyx⟩⟩
  have hDcard : D.card ≤ X.card*(U*cap) := calc
    _ ≤ (X.biUnion cover).card := card_le_card hcover'
    _ ≤ X.card*(U*cap) := card_biUnion_le_card_mul _ _ _ (fun x _ => hslice x)
  have hscaled : B.card*T.card ≤ (4*p^2*U*cap)*B.card := calc
    _ ≤ (2*p*D.card)*T.card := Nat.mul_le_mul_right _ hmass
    _ ≤ (2*p*(X.card*(U*cap)))*T.card :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hDcard)
    _ = (2*p*(U*cap))*(X.card*T.card) := by ring
    _ ≤ (2*p*(U*cap))*(2*p*B.card) := Nat.mul_le_mul_left _ hcenters
    _ = _ := by ring
  rw [Nat.mul_comm B.card T.card] at hscaled
  exact Nat.le_of_mul_le_mul_right hscaled (card_pos.mpr hB)

/-- The upper bound applies to the initial high-popularity pool, even
though its affine cover was extracted at a later, stable threshold. -/
theorem initial_pool_bound (Delta B : Finset V)
    {P R n U cap limit : ℕ} (hB : B.Nonempty) (hsub : B ⊆ Delta)
    (hP : 2≤P) (hR : 0<R) (hn : 0<n)
    (hgrowth : B.card^2 ≤ R^n*(PopularityScale.pool B P).card)
    (hbudget : ∀ i<n,
      (2*(131072*(2*(PopularityScale.loss P i)^2)^6*R^4)+1)*
        (Nat.log 2 (B.card^2)+1) ≤ U)
    (hlimit : U ≤ limit)
    (hsparse : ∀ W : Submodule F V, finrank F W ≤ limit →
      (Delta.filter (fun x => x ∈ W)).card ≤ cap*finrank F W) :
    ∃ i<n, (PopularityScale.pool B P).card ≤
      64*(PopularityScale.loss P i)^4*U*cap := by
  classical
  obtain ⟨i,hi,T,hT,X,hX,D,hD,hsize,hdiff,hcover,hmass,hcenters⟩ :=
    PopularityScale.extract_at_stable_scale B hB hP hR hn hgrowth
  let p := PopularityScale.loss P i
  let k := 131072*(2*p^2)^6*R^4
  have hp : 0 < p := PopularityScale.loss_pos (by omega) i
  have hk : 0 < k := by dsimp [k]; positivity
  have hpool := PopularityScale.pool_nonempty B hB (PopularityScale.loss_ge_two hP i)
  have hTne : T.Nonempty := by
    by_contra h
    have he : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    rw [he,card_empty,Nat.mul_zero] at hsize
    exact (Nat.not_le_of_gt (card_pos.mpr hpool)) hsize
  have hTsize : T.card ≤ B.card^2 :=
    (card_le_card hT).trans (PopularityScale.pool_bound B p)
  have hs : (T-T).card ≤ k*T.card := by
    rw [← differences_eq_sub]
    exact hdiff
  have hr : finrank F (Submodule.span F (T : Set V)) < U :=
    (SmallDifferenceSpan.small_span (F := F) T hTne hk hs).trans_le
      ((Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.log_mono_right hTsize) 1)).trans
        (hbudget i hi))
  have ht := translate_cover_bound (F := F) Delta B T X D hB hsub hD
    hcover hmass hcenters hr hlimit hsparse
  refine ⟨i,hi,?_⟩
  calc
    _ ≤ (PopularityScale.pool B p).card :=
      card_le_card (PopularityScale.initial_pool_le_stable B (by omega) i)
    _ ≤ 16*p^2*T.card := hsize
    _ ≤ 16*p^2*(4*p^2*U*cap) := Nat.mul_le_mul_left _ ht
    _ = _ := by dsimp [p]; ring

#print axioms translate_cover_bound
#print axioms initial_pool_bound

end PopularPoolRankBound
