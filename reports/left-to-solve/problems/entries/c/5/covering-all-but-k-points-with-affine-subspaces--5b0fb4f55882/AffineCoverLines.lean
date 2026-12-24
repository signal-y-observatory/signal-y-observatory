import AffineCover
import Mathlib.FieldTheory.Finiteness
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FinCases

/-! Binary affine lines are exactly unordered pairs of distinct points.
Pin the omitted set B and cover its complement by pairs. -/
namespace SignalY.AffineCover
open Finset
open scoped BigOperators
noncomputable section

theorem flat_card {n d : ℕ} {S : Finset (V n)} (h : S ∈ affineFlats n d) :
    S.card = 2 ^ (n-d) := by
  classical
  unfold affineFlats at h
  obtain ⟨A,⟨a,ha⟩,hr,hA⟩ := (mem_filter.mp h).2
  let e : ↥S ≃ A.direction :=
    { toFun := fun x => ⟨(x : V n) -ᵥ a, AffineSubspace.vsub_mem_direction
        (by change (x : V n) ∈ (A : Set (V n)); rw [← hA]; exact x.property) ha⟩
      invFun := fun v => ⟨(v : V n) +ᵥ a, by change (v : V n) +ᵥ a ∈ (S : Set (V n)); rw [hA]; exact AffineSubspace.vadd_mem_of_mem_direction v.property ha⟩
      left_inv := fun x => Subtype.ext (vsub_vadd (x : V n) a)
      right_inv := fun v => Subtype.ext (vadd_vsub (v : V n) a) }
  rw [← Fintype.card_coe, Fintype.card_congr e, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, hr]

theorem binary_pair_flat {n : ℕ} (hn : 0 < n) {x y : V n} (hxy : x ≠ y) :
    ({x,y} : Finset (V n)) ∈ affineFlats n (n-1) := by
  classical
  let A := affineSpan (ZMod 2) ({x,y} : Set (V n))
  unfold affineFlats
  refine mem_filter.mpr ⟨mem_univ _, A, ⟨x, mem_affineSpan _ (by simp)⟩, ?_, ?_⟩
  · change Module.finrank (ZMod 2) (affineSpan _ _).direction = n-(n-1)
    rw [direction_affineSpan, vectorSpan_pair, finrank_span_singleton (vsub_ne_zero.mpr hxy)]
    omega
  · change (↑({x,y} : Finset (V n)) : Set (V n)) = ↑(affineSpan (ZMod 2) ({x,y} : Set (V n)))
    ext p
    constructor
    · intro hp
      exact mem_affineSpan _ (by simpa using hp)
    · intro hp
      obtain ⟨r,hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp
      fin_cases r
      · change AffineMap.lineMap x y (0 : ZMod 2) = p at hr
        rw [AffineMap.lineMap_apply_zero] at hr
        simp [← hr]
      · change AffineMap.lineMap x y (1 : ZMod 2) = p at hr
        rw [AffineMap.lineMap_apply_one] at hr
        simp [← hr]

theorem binary_line_iff {n : ℕ} (hn : 0 < n) (S : Finset (V n)) :
    S ∈ affineFlats n (n-1) ↔ S.card = 2 := by
  constructor
  · intro h
    rw [flat_card h, show n-(n-1)=1 by omega, pow_one]
  · intro h
    obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp h
    exact binary_pair_flat hn hxy

section Pairs
variable {X : Type*} [DecidableEq X]

theorem pair_count_lower (P : Finset X) (H : Finset (Finset X))
    (h : ∀ S ∈ H, S.card = 2) (he : H.biUnion id = P) :
    (P.card+1)/2 ≤ H.card := by
  have hh := Finset.card_biUnion_le (s := H) (t := id)
  rw [he] at hh
  have hs : (∑ S ∈ H, (id S).card) = H.card * 2 := by
    calc
      _ = ∑ _S ∈ H, (2 : ℕ) := Finset.sum_congr rfl (fun S hS => h S hS)
      _ = _ := by simp
  rw [hs] at hh
  omega

/-- Every complement of size zero or at least two has a minimum pair cover.
For three points use two incident pairs; otherwise peel off a disjoint pair. -/
theorem pair_cover_construct (P : Finset X) (hp : P.card ≠ 1) :
    ∃ H : Finset (Finset X), (∀ S ∈ H, S ⊆ P ∧ S.card = 2) ∧
      H.biUnion id = P ∧ H.card ≤ (P.card+1)/2 := by
  classical
  induction hN : P.card using Nat.strong_induction_on generalizing P with
  | h N ih =>
    by_cases hz : P.card = 0
    · have hP := card_eq_zero.mp hz
      subst P
      exact ⟨∅, by simp, by simp, by simp⟩
    have htwo : 2 ≤ P.card := by omega
    obtain ⟨S,hSP,hS⟩ := exists_subset_card_eq htwo
    let R := P \ S
    have hR : R.card = P.card-2 := by
      dsimp [R]
      rw [card_sdiff_of_subset hSP,hS]
    have hRP : R ⊆ P := sdiff_subset
    have hU : S ∪ R = P := by
      ext z
      simp only [mem_union, R, mem_sdiff]
      constructor
      · rintro (hz | ⟨hz,_⟩)
        · exact hSP hz
        · exact hz
      · intro hz
        by_cases hs : z ∈ S
        · exact Or.inl hs
        · exact Or.inr ⟨hz,hs⟩
    by_cases hthree : P.card = 3
    · obtain ⟨x,hx⟩ := card_eq_one.mp (show R.card = 1 by omega)
      obtain ⟨y,hy⟩ := card_pos.mp (show 0 < S.card by omega)
      have hxP : x ∈ P := hRP (by simp [hx])
      have hxS : x ∉ S := (mem_sdiff.mp (show x ∈ R by simp [hx])).2
      have hxy : x ≠ y := by
        intro h
        exact hxS (h.symm ▸ hy)
      let T : Finset X := {x,y}
      have hT : T ⊆ P ∧ T.card = 2 := by
        constructor
        · intro w hw
          simp [T] at hw
          rcases hw with rfl | rfl
          · exact hxP
          · exact hSP hy
        · simp [T,hxy]
      refine ⟨insert T {S}, ?_, ?_, ?_⟩
      · intro K hK
        simp at hK
        rcases hK with rfl | rfl
        · exact hT
        · exact ⟨hSP,hS⟩
      · rw [biUnion_insert, singleton_biUnion]
        ext w
        rw [← hU,hx]
        simp only [id_eq,mem_union,T,mem_insert,mem_singleton]
        aesop
      · have hb : (insert T ({S} : Finset (Finset X))).card ≤ ({S} : Finset (Finset X)).card+1 :=
          card_insert_le _ _
        simp at hb
        omega
    · obtain ⟨H,hH,hcover,hbound⟩ :=
        ih R.card (by omega) R (by omega) rfl
      refine ⟨insert S H, ?_, ?_, ?_⟩
      · intro T hT
        rcases mem_insert.mp hT with rfl | hT
        · exact ⟨hSP,hS⟩
        · exact ⟨(hH T hT).1.trans hRP,(hH T hT).2⟩
      · rw [biUnion_insert,hcover,id_eq,hU]
      · have hb := card_insert_le S H
        omega

end Pairs

theorem line_cover_exact {n : ℕ} (hn : 0 < n) (B : Finset (V n)) :
    (∃ H ⊆ affineFlats n (n-1), omitted H = B) ↔
      (univ \ B).card ≠ 1 := by
  classical
  constructor
  · rintro ⟨H,hH,hB⟩ hp
    obtain ⟨x,hx⟩ := card_eq_one.mp hp
    have hc : H.biUnion id = univ \ B := by
      rw [← hB]
      ext p
      simp [omitted]
    have hxH : x ∈ H.biUnion id := by rw [hc,hx]; simp
    obtain ⟨S,hS,hxS⟩ := mem_biUnion.mp hxH
    have hsubset : S ⊆ univ \ B := by
      intro p hp
      rw [← hc]
      exact mem_biUnion.mpr ⟨S,hS,hp⟩
    have hh := card_le_card hsubset
    rw [(binary_line_iff hn S).mp (hH hS),hp] at hh
    omega
  · intro hp
    obtain ⟨H,hH,hc,_⟩ := pair_cover_construct (univ \ B) hp
    refine ⟨H,fun S hS => (binary_line_iff hn S).mpr (hH S hS).2,?_⟩
    rw [omitted,hc]
    ext p
    simp

theorem line_cover_minimum {n : ℕ} (hn : 0 < n) (B : Finset (V n))
    (hp : (univ \ B).card ≠ 1) :
    let m := ((univ \ B).card+1)/2
    (∃ H ⊆ affineFlats n (n-1), H.card = m ∧ omitted H = B) ∧
      ∀ H ⊆ affineFlats n (n-1), omitted H = B → m ≤ H.card := by
  classical
  dsimp
  have hlower : ∀ H ⊆ affineFlats n (n-1), omitted H = B →
      ((univ \ B).card+1)/2 ≤ H.card := by
    intro H hH hB
    apply pair_count_lower _ H (fun S hS => (binary_line_iff hn S).mp (hH hS))
    rw [← hB]
    ext p
    simp [omitted]
  obtain ⟨H,hH,hc,hbound⟩ := pair_cover_construct (univ \ B) hp
  have hsub : H ⊆ affineFlats n (n-1) := fun S hS =>
    (binary_line_iff hn S).mpr (hH S hS).2
  have hB : omitted H = B := by
    rw [omitted,hc]
    ext p
    simp
  exact ⟨⟨H,hsub,le_antisymm hbound (hlower H hsub hB),hB⟩,hlower⟩

theorem binary_space_card (n : ℕ) : (univ : Finset (V n)).card = 2^n := by
  rw [card_univ, Fintype.card_pi_const, ZMod.card]

theorem binary_complement_card {n : ℕ} (B : Finset (V n)) :
    (univ \ B).card = 2^n-B.card := by
  rw [card_sdiff_of_subset (subset_univ B), binary_space_card]

theorem line_attainable_k {n k : ℕ} (hn : 0 < n) (hk : k ≤ 2^n) :
    (∃ H ⊆ affineFlats n (n-1), (omitted H).card = k) ↔ 2^n-k ≠ 1 := by
  classical
  constructor
  · rintro ⟨H,hH,hk'⟩
    have hp := (line_cover_exact hn (omitted H)).mp ⟨H,hH,rfl⟩
    rwa [binary_complement_card,hk'] at hp
  · intro hp
    have hk' : k ≤ (univ : Finset (V n)).card := by rwa [binary_space_card]
    obtain ⟨B,_,hB⟩ := exists_subset_card_eq hk'
    obtain ⟨H,hH,he⟩ := (line_cover_exact hn B).mpr (by rwa [binary_complement_card,hB])
    exact ⟨H,hH,by rw [he,hB]⟩

theorem line_minimum_k {n k : ℕ} (hn : 0 < n) (hk : k ≤ 2^n)
    (hp : 2^n-k ≠ 1) :
    let m := (2^n-k+1)/2
    (∃ H ⊆ affineFlats n (n-1), H.card = m ∧ (omitted H).card = k) ∧
       ∀ H ⊆ affineFlats n (n-1), (omitted H).card = k → m ≤ H.card := by
  classical
  dsimp
  have hk' : k ≤ (univ : Finset (V n)).card := by rwa [binary_space_card]
  obtain ⟨B,_,hB⟩ := exists_subset_card_eq hk'
  have hP : (univ \ B).card = 2^n-k := by rw [binary_complement_card,hB]
  obtain ⟨⟨H,hH,hcard,he⟩,_⟩ := line_cover_minimum hn B (by rwa [hP])
  refine ⟨⟨H,hH,by simpa only [hP] using hcard,by rw [he,hB]⟩,?_⟩
  intro G hG hGk
  have hPG : (univ \ omitted G).card = 2^n-k := by rw [binary_complement_card,hGk]
  have h := (line_cover_minimum hn (omitted G) (by rwa [hPG])).2 G hG rfl
  simpa only [hPG] using h

end
end SignalY.AffineCover

#print axioms SignalY.AffineCover.flat_card
#print axioms SignalY.AffineCover.binary_pair_flat
#print axioms SignalY.AffineCover.binary_line_iff
#print axioms SignalY.AffineCover.pair_count_lower
#print axioms SignalY.AffineCover.pair_cover_construct
#print axioms SignalY.AffineCover.line_cover_exact
#print axioms SignalY.AffineCover.line_cover_minimum

#print axioms SignalY.AffineCover.binary_space_card
#print axioms SignalY.AffineCover.binary_complement_card
#print axioms SignalY.AffineCover.line_attainable_k
#print axioms SignalY.AffineCover.line_minimum_k
