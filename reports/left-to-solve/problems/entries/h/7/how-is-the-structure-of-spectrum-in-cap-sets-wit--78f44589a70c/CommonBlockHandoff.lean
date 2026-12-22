import SecondLevelExtraction
import PopularDifferenceEnergy
import SpectrumCoverBudget

/-! Assemble the original disjoint block covers into one common spectrum
cover, then extract disjoint pieces in the span of one actual offset set.
The non-smoothing and source-scale envelopes remain explicit inputs. -/
namespace CommonBlockHandoff

open Finset Module
open Classical
open scoped Pointwise

variable {F V J : Type*} [Field F] [AddCommGroup V] [Module F V]
  [Module.Finite F V] [DecidableEq V]

/-- The two existing counts have the same exact original ordered pairs. -/
theorem rep_eq_fiber (B : Finset V) (q : V) :
    MixedEnergyGraph.rep B q =
      (PopularDifferenceEnergy.fiber (B ×ˢ B) PopularDifferenceEnergy.diff q).card := by
  let e : V ↪ V × V := ⟨fun x => (x,x-q),fun x y h => congrArg Prod.fst h⟩
  have he : (MixedEnergyGraph.representations B q).map e =
      PopularDifferenceEnergy.fiber (B ×ˢ B) PopularDifferenceEnergy.diff q := by
    ext p
    constructor
    · intro hp
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hp
      obtain ⟨hx,hxq⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hx,hxq⟩,by change x-(x-q)=q; abel⟩
    · intro hp
      obtain ⟨hm,hr⟩ := mem_filter.mp hp
      obtain ⟨hx,hy⟩ := mem_product.mp hm
      have heq : p.1-q=p.2 := by
        change p.1-p.2=q at hr
        rw [← hr]
        simp
      exact mem_map.mpr ⟨p.1,mem_filter.mpr ⟨hx,heq.symm ▸ hy⟩,by
        change (p.1,p.1-q)=p
        rw [heq]⟩
  rw [← he,card_map]
  rfl

theorem common_universe (Delta D : Finset V) {N A B m u : ℕ}
    (hN : 0<N) (hA : 0<A)
    (hm : N*A ≤ B*m) (hu : N^5 ≤ B*A^2*u)
    (hD : ∀ d ∈ D, m ≤ MixedEnergyGraph.rep Delta d)
    (hE : PopularDifferenceEnergy.sumEnergy8 Delta ≤ B*N^15) :
    (MixedEnergyGraph.popular D u).card ≤ B^7*N := by
  apply PopularDifferenceEnergy.source_universe_sum Delta D (MixedEnergyGraph.popular D u)
    hN hA hm hu
  · intro d hd
    rw [← rep_eq_fiber]
    exact hD d hd
  · intro q hq
    rw [← rep_eq_fiber]
    exact (mem_filter.mp hq).2
  · exact hE

/-- One family of actual original block covers and their witnesses. -/
structure Covers (I : Finset J) (Delta D : Finset V) (u P k : ℕ) where
  block : J → Finset V
  center : J → Finset V
  offset : J → Finset V
  covered : J → Finset V
  disjoint : (I : Set J).PairwiseDisjoint block
  inSpectrum : ∀ j ∈ I, block j ⊆ Delta
  center_in : ∀ j ∈ I, center j ⊆ block j
  offset_nonempty : ∀ j ∈ I, (offset j).Nonempty
  offset_in : ∀ j ∈ I, offset j ⊆ MixedEnergyGraph.popular D u
  covered_in : ∀ j ∈ I, covered j ⊆ block j
  cover : ∀ j ∈ I, covered j ⊆ (center j).biUnion
    (fun x => SpectrumPieceExtraction.shift x (offset j))
  mass : ∀ j ∈ I, (block j).card ≤ P*(covered j).card
  center_budget : ∀ j ∈ I, (center j).card*(offset j).card ≤ P*(block j).card
  small : ∀ j ∈ I, (offset j-offset j).card ≤ k*(offset j).card

/-- Turn the already checked fixed-pool extraction at each block into
one family, without substituting new source blocks or offsets. -/
theorem family_from_second (I : Finset J) (Delta D : Finset V)
    (B K : J → Finset V) {u L R : ℕ} (hu : 0<u) (hL : 0<L)
    (hdis : (I : Set J).PairwiseDisjoint B)
    (hsub : ∀ j ∈ I, B j ⊆ Delta)
    (hB : ∀ j ∈ I, (B j).Nonempty)
    (hC : ∀ j ∈ I, (SecondLevelBlockTransfer.second D (K j) u).Nonempty)
    (hI : ∀ j ∈ I, (B j).card*(SecondLevelBlockTransfer.second D (K j) u).card ≤
      L*SecondLevelExtraction.incidence (B j) (SecondLevelBlockTransfer.second D (K j) u))
    (hpool : ∀ j ∈ I, (PopularityScale.pool (B j) (2*(2*L)^2)).card*(2*L) ≤
      R*(SecondLevelBlockTransfer.second D (K j) u).card) :
    ∃ C : Covers I Delta D u (4*L) (131072*(2*(2*L)^2)^6*R^4),
      C.block = B := by
  classical
  have he (j : J) : ∃ T X Z : Finset V, j ∈ I →
      T ⊆ MixedEnergyGraph.popular D u ∧ T.Nonempty ∧ X ⊆ B j ∧ Z ⊆ B j ∧
      (T-T).card ≤ (131072*(2*(2*L)^2)^6*R^4)*T.card ∧
      Z ⊆ X.biUnion (fun x => SpectrumPieceExtraction.shift x T) ∧
      (B j).card ≤ 4*L*Z.card ∧ X.card*T.card ≤ 4*L*(B j).card := by
    by_cases hj : j ∈ I
    · obtain ⟨T,hT,X,hX,Z,hZ,hpop,hcount,hdiff,hcover,hmass,hcenters,_⟩ :=
        SecondLevelExtraction.extract_actual_second (B j) D (K j) hu
          (hB j hj) (hC j hj) hL (hI j hj) (hpool j hj)
      have hne : T.Nonempty := by
        apply card_pos.mp
        by_contra! hzero
        have hz : T.card=0 := by omega
        rw [hz,mul_zero] at hcount
        exact (Nat.not_le_of_gt (card_pos.mpr (hC j hj))) hcount
      have hs : (T-T).card ≤ (131072*(2*(2*L)^2)^6*R^4)*T.card := by
        rw [← PopularPoolRankBound.differences_eq_sub]
        exact hdiff
      exact ⟨T,X,Z,fun _ => ⟨hpop,hne,hX,hZ,hs,hcover,hmass,hcenters⟩⟩
    · exact ⟨∅,∅,∅,fun h => (hj h).elim⟩
  choose T X Z h using he
  refine ⟨⟨B,X,T,Z,hdis,hsub,?_,?_,?_,?_,?_,?_,?_,?_⟩,rfl⟩
  · intro j hj; exact (h j hj).2.2.1
  · intro j hj; exact (h j hj).2.1
  · intro j hj; exact (h j hj).1
  · intro j hj; exact (h j hj).2.2.2.1
  · intro j hj; exact (h j hj).2.2.2.2.2.1
  · intro j hj; exact (h j hj).2.2.2.2.2.2.1
  · intro j hj; exact (h j hj).2.2.2.2.2.2.2
  · intro j hj; exact (h j hj).2.2.2.2.1

theorem Covers.union_mass {I : Finset J} {Delta D : Finset V} {u P k : ℕ}
    (C : Covers I Delta D u P k) :
    (I.biUnion C.block).card ≤ P*(I.biUnion C.covered).card := by
  have hd : (I : Set J).PairwiseDisjoint C.covered := by
    intro i hi j hj hij
    change Disjoint (C.covered i) (C.covered j)
    rw [disjoint_left]
    intro x hx hy
    exact (disjoint_left.mp (C.disjoint hi hj hij)) (C.covered_in i hi hx) (C.covered_in j hj hy)
  rw [card_biUnion C.disjoint,card_biUnion hd,mul_sum]
  exact sum_le_sum C.mass

theorem Covers.union_in {I : Finset J} {Delta D : Finset V} {u P k : ℕ}
    (C : Covers I Delta D u P k) :
    I.biUnion C.covered ⊆ Delta := by
  intro x hx
  obtain ⟨j,hj,hx⟩ := mem_biUnion.mp hx
  exact C.inSpectrum j hj (C.covered_in j hj hx)

theorem Covers.union_cover {I : Finset J} {Delta D : Finset V} {u P k : ℕ}
    (C : Covers I Delta D u P k) :
    I.biUnion C.covered ⊆ I.biUnion (fun j => (C.center j).biUnion
      (fun x => SpectrumPieceExtraction.shift x (C.offset j))) := by
  intro x hx
  obtain ⟨j,hj,hx⟩ := mem_biUnion.mp hx
  exact mem_biUnion.mpr ⟨j,hj,C.cover j hj hx⟩

theorem Covers.center_union_budget {I : Finset J} {Delta D : Finset V} {u P k : ℕ}
    (C : Covers I Delta D u P k) {N Q R : ℕ} (hN : 0<N)
    (hsize : ∀ j ∈ I, N ≤ Q*(C.offset j).card)
    (hDelta : Delta.card ≤ R*N^3) :
    (I.biUnion C.center).card ≤ (Q*P)*R*N^2 := by
  apply SpectrumCoverBudget.centers_from_blocks I C.block C.center Delta hN
    C.disjoint C.inSpectrum _ hDelta
  intro j hj
  calc
    _ ≤ (Q*(C.offset j).card)*(C.center j).card := Nat.mul_le_mul_right _ (hsize j hj)
    _ = Q*((C.center j).card*(C.offset j).card) := by ring
    _ ≤ Q*(P*(C.block j).card) := Nat.mul_le_mul_left _ (C.center_budget j hj)
    _ = _ := by ring

/-- All pieces retain their actual offsets in the same selected original
set, and hence in its linear span. The rank and both size bounds are
explicit. -/
theorem assemble {I : Finset J} {Delta D : Finset V} {u P k : ℕ}
    (C : Covers I Delta D u P k) {N A B m S Q R U W : ℕ}
    (hI : I.Nonempty) (hN : 0<N) (hA : 0<A) (hk : 0<k) (hU : 0<U) (hW : 0<W)
    (hD : ∀ d ∈ D, m ≤ MixedEnergyGraph.rep Delta d)
    (hE : PopularDifferenceEnergy.sumEnergy8 Delta ≤ B*N^15)
    (hm : N*A ≤ B*m) (hu : N^5 ≤ B*A^2*u)
    (hMass : N^3 ≤ S*(I.biUnion C.block).card) (hSP : S*P ≤ W)
    (hOffset : ∀ j ∈ I, N ≤ Q*(C.offset j).card)
    (hDelta : Delta.card ≤ R*N^3) (hCenter : (Q*P)*R ≤ W)
    (hLocal : ∀ j ∈ I, (C.center j).card ≤ U)
    (hUI : U*I.card ≤ W*N^2) (hPool : B^7 ≤ W) :
    ∃ j ∈ I, ∃ H : Submodule F V, ∃ labels : Finset V,
      ∃ offsets : V → Finset V, ∃ Z rest : Finset V,
      labels ⊆ I.biUnion C.center ∧ Z ⊆ I.biUnion C.covered ∧
      N^3 ≤ 4*W^4*Z.card ∧
      finrank F H < (2*k+1)*(Nat.log 2 (W*N)+1) ∧
      N^2 ≤ (2*(W+4*W^4)*(W+4*W^4))*labels.card ∧
      (∀ a ∈ labels, N ≤ (2*(W+4*W^4)*(W+4*W^4))*(offsets a).card ∧
        offsets a ⊆ C.offset j ∧ (∀ x ∈ offsets a, x ∈ H) ∧
        offsets a ⊆ MixedEnergyGraph.popular D u ∧
        SpectrumPieceExtraction.shift a (offsets a) ⊆ Delta) ∧
      (∀ a ∈ labels, ∀ b ∈ labels, a ≠ b →
        Disjoint (SpectrumPieceExtraction.shift a (offsets a))
          (SpectrumPieceExtraction.shift b (offsets b))) ∧
      (∀ a ∈ labels, Disjoint rest (SpectrumPieceExtraction.shift a (offsets a))) ∧
      rest ∪ labels.biUnion (fun a => SpectrumPieceExtraction.shift a (offsets a)) = Z := by
  let pool := MixedEnergyGraph.popular D u
  let Y := I.biUnion C.covered
  let X := I.biUnion C.center
  let loss := W+4*W^4
  have hpool : pool.card ≤ W*N :=
    (common_universe Delta D hN hA hm hu hD hE).trans (Nat.mul_le_mul_right _ hPool)
  have hpoolne : pool.Nonempty := by
    obtain ⟨j,hj⟩ := hI
    exact (C.offset_nonempty j hj).mono (C.offset_in j hj)
  have hmassY : N^3 ≤ W*Y.card := calc
    _ ≤ S*(I.biUnion C.block).card := hMass
    _ ≤ S*(P*Y.card) := Nat.mul_le_mul_left _ C.union_mass
    _ = (S*P)*Y.card := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hSP
  have hcenter : X.card ≤ W*N^2 :=
    (C.center_union_budget hN hOffset hDelta).trans (Nat.mul_le_mul_right _ hCenter)
  obtain ⟨j,hj,Z,hZ,H,hH,hRank,hcover,hMassZ⟩ :=
    SmallDifferenceSpan.common_cover_small_span (F := F) I Y pool C.offset C.center
      hI hU hpoolne hk C.offset_in hLocal C.offset_nonempty
      (fun j hj => (card_le_card (C.offset_in j hj)).trans hpool)
      C.small C.union_cover
  have hZmass := CommonSpectrumCover.mass_scale hN hmassY hpool hUI hMassZ
  have hZDelta : Z ⊆ Delta := hZ.trans C.union_in
  have hLoss : 0<loss := by dsimp [loss]; omega
  have hmass : N^3 ≤ loss*Z.card := hZmass.trans
    (Nat.mul_le_mul_right _ (by dsimp [loss]; omega))
  have hX : X.card ≤ loss*N^2 := hcenter.trans
    (Nat.mul_le_mul_right _ (by dsimp [loss]; omega))
  have hT : (C.offset j).card ≤ loss*N :=
    ((card_le_card (C.offset_in j hj)).trans hpool).trans
      (Nat.mul_le_mul_right _ (by dsimp [loss]; omega))
  obtain ⟨labels,hlabels,O,rest,hcount,hpieces,hdis,hrest,hpartition⟩ :=
    SpectrumCoverBudget.extract_at_source_scale X (C.offset j) Z Delta
      (C.offset j : Set V) hN hLoss hZDelta (fun x hx => hx) hcover hmass hX hT
  refine ⟨j,hj,H,labels,O,Z,rest,hlabels,hZ,hZmass,hRank,hcount,?_,hdis,hrest,hpartition⟩
  intro a ha
  obtain ⟨hsize,hmem,hsub⟩ := hpieces a ha
  exact ⟨hsize,hmem,fun x hx => hH x (hmem x hx),
    (show O a ⊆ C.offset j from hmem).trans (C.offset_in j hj),hsub⟩

#print axioms rep_eq_fiber
#print axioms common_universe
#print axioms family_from_second
#print axioms assemble

end CommonBlockHandoff
