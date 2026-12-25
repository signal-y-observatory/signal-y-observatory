import PolygonOddDirections

open Set MeasureTheory
open scoped BigOperators ENNReal
namespace PolygonDirectionCount
open Classical
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p
open ReflectedAreaConvexity QuadrilateralEdgeStrip PentagonPairRestriction
open PolygonOddDirections

/-- Counting incidences in both directions forces exact multiplicity two. -/
theorem exact_incidence {m : ℕ} (P R : Fin m → Fin m → Prop)
    (hn3 : ∀ i j k, i≠j→i≠k→j≠k→P i j→P i k→False)
    (hshare : ∀ i j k, R i k→R j k→P i j)
    (htwo : ∀ i, ∃ j k, j≠k ∧ R i j ∧ R i k) :
    (∀ i, (Finset.univ.filter (R i)).card=2) ∧
    (∀ j, (Finset.univ.filter (fun i => R i j)).card=2) := by
  classical
  let Q (i : Fin m) := Finset.univ.filter (P i)
  let M (i : Fin m) := Finset.univ.filter (R i)
  let N (j : Fin m) := Finset.univ.filter (fun i => R i j)
  have hQ (i : Fin m) : (Q i).card≤2 := by
    by_cases h : ∃ j, j≠i ∧ P i j
    · obtain ⟨j,hji,hp⟩ := h
      have hsub : Q i⊆{i,j} := by
        intro k hk
        have hpk : P i k := (Finset.mem_filter.mp hk).2
        simp only [Finset.mem_insert,Finset.mem_singleton]
        by_contra! hn
        exact hn3 i j k hji.symm hn.1.symm hn.2.symm hp hpk
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    · have hsub : Q i⊆{i} := by
        intro j hj
        have hp : P i j := (Finset.mem_filter.mp hj).2
        simp only [Finset.mem_singleton]
        by_contra hn
        exact h ⟨j,hn,hp⟩
      exact (Finset.card_le_card hsub).trans (by simp)
  have hM (i : Fin m) : 2≤(M i).card := by
    obtain ⟨j,k,hjk,hj,hk⟩ := htwo i
    have hsub : ({j,k}:Finset (Fin m))⊆M i := by
      intro z hz
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl|rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩
    rw [← Finset.card_pair hjk]
    exact Finset.card_le_card hsub
  have hN (j : Fin m) : (N j).card≤2 := by
    by_cases h : (N j).Nonempty
    · obtain ⟨i,hi⟩ := h
      apply (Finset.card_le_card (show N j ⊆ Q i from ?_)).trans (hQ i)
      intro k hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hshare i k j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hk).2⟩
    · have he : N j=∅ := Finset.not_nonempty_iff_eq_empty.mp h
      simp [he]
  have hsum : (∑ i : Fin m, (M i).card) = ∑ j : Fin m, (N j).card := by
    simp only [M,N,Finset.card_eq_sum_ones,Finset.sum_filter]
    exact Finset.sum_comm
  have hl : (∑ _i : Fin m, (2:ℕ)) ≤ ∑ i : Fin m, (M i).card :=
    Finset.sum_le_sum (fun i _ => hM i)
  have hu : (∑ j : Fin m, (N j).card) ≤ ∑ _j : Fin m, (2:ℕ) :=
    Finset.sum_le_sum (fun j _ => hN j)
  constructor
  · intro i
    change (M i).card=2
    by_contra he
    have ht : (∑ _i : Fin m, (2:ℕ)) < ∑ i : Fin m, (M i).card :=
      Finset.sum_lt_sum (fun j _ => hM j) ⟨i,Finset.mem_univ _,by have := hM i; omega⟩
    omega
  · intro j
    change (N j).card=2
    by_contra he
    have ht : (∑ j : Fin m, (N j).card) < ∑ _j : Fin m, (2:ℕ) :=
      Finset.sum_lt_sum (fun k _ => hN k) ⟨j,Finset.mem_univ _,by have := hN j; omega⟩
    omega

/-- The two incidences at each vertex force a distinct partner for
every edge, and the at-most-two direction rule makes it unique. -/
theorem unique_partner {m : ℕ} (P R : Fin m → Fin m → Prop)
    (_hsym : ∀ i j, P i j→P j i)
    (hn3 : ∀ i j k, i≠j→i≠k→j≠k→P i j→P i k→False)
    (hshare : ∀ i j k, R i k→R j k→P i j)
    (htwo : ∀ i, ∃ j k, j≠k ∧ R i j ∧ R i k) :
    ∀ i, ∃! j, i≠j ∧ P i j := by
  classical
  have hcounts := exact_incidence P R hn3 hshare htwo
  intro i
  obtain ⟨j,k,hjk,hij,hik⟩ := htwo i
  let N := Finset.univ.filter (fun l => R l j)
  have hcard : N.card=2 := hcounts.2 j
  have hi : i ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij⟩
  have hlt : ({i}:Finset (Fin m)).card < N.card := by simp [hcard]
  obtain ⟨l,hl,hli⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hne : i≠l := by simpa [ne_comm] using hli
  have hpar := hshare i l j hij (Finset.mem_filter.mp hl).2
  refine ⟨l,⟨hne,hpar⟩,?_⟩
  intro z hz
  by_contra hzl
  exact hn3 i l z hne hz.1 (fun h => hzl h.symm) hpar hz.2

/-- A finite linearly ordered set with a fixed-point-free involution
has even cardinal: the smaller and larger endpoints are bijective. -/
theorem even_of_partner {m : ℕ} (f : Fin m → Fin m)
    (hinv : Function.Involutive f) (hne : ∀ i, f i≠i) : Even m := by
  classical
  let A := Finset.univ.filter (fun i : Fin m => i < f i)
  let B := Finset.univ.filter (fun i : Fin m => f i < i)
  have hImage : A.image f = B := by
    ext j
    constructor
    · intro hj
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [hinv i]; exact (Finset.mem_filter.mp hi).2⟩
    · intro hj
      refine Finset.mem_image.mpr ⟨f j,?_,hinv j⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [hinv j]; exact (Finset.mem_filter.mp hj).2⟩
  have hcard : A.card=B.card := by rw [← hImage,Finset.card_image_of_injective _ hinv.injective]
  have hd : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro i hi hj
    exact (lt_asymm (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2)
  have hu : A∪B=Finset.univ := by
    ext i
    simp only [Finset.mem_union,Finset.mem_univ,iff_true]
    rcases lt_or_gt_of_ne (hne i) with h|h
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  have he := Finset.card_union_of_disjoint hd
  rw [hu,Finset.card_univ,Fintype.card_fin,← hcard] at he
  exact ⟨A.card,he⟩

/-- Exact incidence yields an even number of edge sites. -/
theorem even_direction_count {m : ℕ} (P R : Fin m → Fin m → Prop)
    (hsym : ∀ i j, P i j→P j i)
    (hn3 : ∀ i j k, i≠j→i≠k→j≠k→P i j→P i k→False)
    (hshare : ∀ i j k, R i k→R j k→P i j)
    (htwo : ∀ i, ∃ j k, j≠k ∧ R i j ∧ R i k) : Even m := by
  classical
  have h := unique_partner P R hsym hn3 hshare htwo
  let f : Fin m → Fin m := fun i => Classical.choose (h i).exists
  have hf (i : Fin m) : i≠f i ∧ P i (f i) := Classical.choose_spec (h i).exists
  have huni (i j : Fin m) (hj : i≠j ∧ P i j) : j=f i := by
    by_contra he
    exact hn3 i j (f i) hj.1 (hf i).1 he hj.2 (hf i).2
  apply even_of_partner f
  · intro i
    exact (huni (f i) i ⟨(hf i).1.symm,hsym _ _ (hf i).2⟩).symm
  · exact fun i => (hf i).1.symm

theorem strict_polygon_even {n : ℕ} (v : Fin (n+3) → P) (C : Set P)
    (hC : C=convexHull ℝ (Set.range v)) (hc : IsCompact C) (hint : (interior C).Nonempty)
    (hstrict : strictSides v) (hedge : ∀ i,edgeSide C (v i) (v (i+1)))
    (hconst : constantBoundary C) :
    Even (n+3) ∧ (∀ i, ∃! j, i≠j ∧ Parallel v i j) := by
  have hedge' : ∀ i,edgeSide (convexHull ℝ (Set.range v)) (v i) (v (i+1)) := hC ▸ hedge
  have hs := parallel_symm v
  have hn := no_three_parallel v hstrict hedge'
  have hshare (i j k : Fin (n+3)) (h₁ : readLevel v i k=0) (h₂ : readLevel v j k=0) :
      Parallel v i j := common_midline_parallel v C hC hc hint hstrict hedge hconst i j k h₁ h₂
  have ht := two_midline_vertices v C hC hstrict hedge hc hint hconst
  exact ⟨even_direction_count (Parallel v) (fun i j => readLevel v i j=0) hs hn hshare ht,
    unique_partner (Parallel v) (fun i j => readLevel v i j=0) hs hn hshare ht⟩

/-- Every original vertex lies on exactly two edge midlines, and
every edge midline contains exactly two original vertices. -/
theorem strict_polygon_exact_midlines {n : ℕ} (v : Fin (n+3) → P) (C : Set P)
    (hC : C=convexHull ℝ (Set.range v)) (hc : IsCompact C) (hint : (interior C).Nonempty)
    (hstrict : strictSides v) (hedge : ∀ i,edgeSide C (v i) (v (i+1)))
    (hconst : constantBoundary C) :
    (∀ i, (Finset.univ.filter (fun j => readLevel v i j=0)).card=2) ∧
    (∀ j, (Finset.univ.filter (fun i => readLevel v i j=0)).card=2) := by
  have hedge' : ∀ i,edgeSide (convexHull ℝ (Set.range v)) (v i) (v (i+1)) := hC ▸ hedge
  exact exact_incidence (Parallel v) (fun i j => readLevel v i j=0)
    (no_three_parallel v hstrict hedge')
    (common_midline_parallel v C hC hc hint hstrict hedge hconst)
    (two_midline_vertices v C hC hstrict hedge hc hint hconst)

theorem strict_odd_polygon_not_constant {n : ℕ} (v : Fin (n+3) → P) (C : Set P)
    (hC : C=convexHull ℝ (Set.range v)) (hc : IsCompact C) (hint : (interior C).Nonempty)
    (hstrict : strictSides v) (hedge : ∀ i,edgeSide C (v i) (v (i+1)))
    (hodd : Odd (n+3)) : ¬ constantBoundary C := by
  intro hconst
  have he := (strict_polygon_even v C hC hc hint hstrict hedge hconst).1
  exact (Nat.not_even_iff_odd.mpr hodd) he

#print axioms exact_incidence
#print axioms unique_partner
#print axioms even_of_partner
#print axioms even_direction_count
#print axioms strict_polygon_even
#print axioms strict_polygon_exact_midlines
#print axioms strict_odd_polygon_not_constant
end
end PolygonDirectionCount
