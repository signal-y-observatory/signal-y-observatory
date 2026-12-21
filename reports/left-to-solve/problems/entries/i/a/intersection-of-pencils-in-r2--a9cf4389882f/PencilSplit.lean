import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Data.Set.Card
import Mathlib.Data.Real.Basic

open Set
open scoped Affine

namespace PencilSplit

variable {k V P : Type*} [Field k] [AddCommGroup V] [Module k V] [AffineSpace V P]
variable [FiniteDimensional k V]

lemma line_collinear (l : AffineSubspace k P) (hl : Module.finrank k l.direction = 1) :
    Collinear k (l : Set P) := by
  apply collinear_iff_finrank_le_one.mpr
  rw [← direction_affineSpan, AffineSubspace.affineSpan_coe, hl]

lemma eq_join_of_two_points {l : AffineSubspace k P}
    (hl : Module.finrank k l.direction = 1) {a b : P}
    (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) : l = line[k,a,b] := by
  rw [← AffineSubspace.affineSpan_coe l]
  exact ((line_collinear l hl).affineSpan_eq_of_ne ha hb hab).symm

lemma same_readings_same_point {l m : AffineSubspace k P}
    (hl : Module.finrank k l.direction = 1) (hm : Module.finrank k m.direction = 1)
    (hne : l ≠ m) {x y : P} (hxl : x ∈ l) (hxm : x ∈ m) (hyl : y ∈ l) (hym : y ∈ m) :
    x = y := by
  by_contra hxy
  exact hne ((eq_join_of_two_points hl hxl hyl hxy).trans (eq_join_of_two_points hm hxm hym hxy).symm)

def Covers (A : Finset (AffineSubspace k P)) (x : P) : Prop := ∃ l ∈ A, x ∈ l

lemma count_pairs (S : Set P) (A B : Finset (AffineSubspace k P))
    (hA : ∀ l ∈ A, Module.finrank k l.direction = 1)
    (hB : ∀ l ∈ B, Module.finrank k l.direction = 1)
    (hread : ∀ x ∈ S, ∃ l ∈ A, ∃ m ∈ B, l ≠ m ∧ x ∈ l ∧ x ∈ m) :
    S.encard ≤ ((A.card * B.card : ℕ) : ℕ∞) := by
  classical
  let T : Set (AffineSubspace k P × AffineSubspace k P) := ↑(A ×ˢ B)
  have h (x : S) : ∃ t : T, t.val.1 ≠ t.val.2 ∧ (x : P) ∈ t.val.1 ∧ (x : P) ∈ t.val.2 := by
    obtain ⟨l, hl, m, hm, hne, hxl, hxm⟩ := hread x x.property
    exact ⟨⟨(l,m), Finset.mem_product.mpr ⟨hl,hm⟩⟩, hne, hxl, hxm⟩
  choose f hf using h
  let e : S ↪ T := ⟨f, by
    intro x y he
    apply Subtype.ext
    have hmem : (f x).val ∈ A ×ˢ B := (f x).property
    have hx := hf x
    have hy := hf y
    rw [← he] at hy
    exact same_readings_same_point (hA _ (Finset.mem_product.mp hmem).1)
      (hB _ (Finset.mem_product.mp hmem).2) hx.1 hx.2.1 hx.2.2 hy.2.1 hy.2.2⟩
  simpa [T] using e.encard_le

lemma count_on_line (S : Set P) (C : Finset (AffineSubspace k P))
    (d : AffineSubspace k P) (hd : Module.finrank k d.direction = 1)
    (hC : ∀ l ∈ C, Module.finrank k l.direction = 1)
    (hs : ∀ x ∈ S, x ∈ d ∧ ∃ l ∈ C, l ≠ d ∧ x ∈ l) :
    S.encard ≤ (C.card : ℕ∞) := by
  classical
  let T : Set (AffineSubspace k P) := C
  have h (x : S) : ∃ l : T, l.val ≠ d ∧ (x : P) ∈ l.val := by
    obtain ⟨l, hl, hne, hxl⟩ := (hs x x.property).2
    exact ⟨⟨l,hl⟩, hne,hxl⟩
  choose f hf using h
  let e : S ↪ T := ⟨f, by
    intro x y he
    apply Subtype.ext
    have hy := hf y
    rw [← he] at hy
    exact same_readings_same_point (hC _ (f x).property) hd
      (hf x).1 (hf x).2 (hs x x.property).1 hy.2 (hs y y.property).1⟩
  simpa [T] using e.encard_le

/-- Count the points visible to three pencils. Off the baseline a pair
of exact readings recovers the point. On the baseline a reading from
a center off it recovers the point. If the baseline is in both first
pencils, it is removed from both off-baseline reading sets. -/
theorem three_pencils_quadratic
    (a b c : P) (hab : a ≠ b) (hc : c ∉ line[k,a,b])
    (A B C : Finset (AffineSubspace k P)) (n : ℕ)
    (hA : A.card ≤ n ∧ ∀ l ∈ A, Module.finrank k l.direction = 1 ∧ a ∈ l)
    (hB : B.card ≤ n ∧ ∀ l ∈ B, Module.finrank k l.direction = 1 ∧ b ∈ l)
    (hC : C.card ≤ n ∧ ∀ l ∈ C, Module.finrank k l.direction = 1 ∧ c ∈ l)
    (S : Set P) (hs : ∀ x ∈ S, Covers A x ∧ Covers B x ∧ Covers C x) :
    S.encard ≤ ((n*n : ℕ) : ℕ∞) := by
  classical
  let d : AffineSubspace k P := line[k,a,b]
  by_cases hd : d ∈ A ∧ d ∈ B
  · let U : Set P := {x ∈ S | x ∈ d}
    let W : Set P := {x ∈ S | x ∉ d}
    have hu : U.encard ≤ (C.card : ℕ∞) :=
      count_on_line U C d (hA.2 d hd.1).1 (fun l hl => (hC.2 l hl).1) (by
        intro x hx
        obtain ⟨l, hl, hxl⟩ := (hs x hx.1).2.2
        refine ⟨hx.2, l, hl, ?_, hxl⟩
        intro he
        apply hc
        change c ∈ d
        rw [← he]
        exact (hC.2 l hl).2)
    have hw : W.encard ≤ (((A.erase d).card * (B.erase d).card : ℕ) : ℕ∞) :=
      count_pairs W (A.erase d) (B.erase d)
        (fun l hl => (hA.2 l (Finset.mem_of_mem_erase hl)).1)
        (fun l hl => (hB.2 l (Finset.mem_of_mem_erase hl)).1) (by
          intro x hx
          obtain ⟨⟨l, hl, hxl⟩, ⟨m, hm, hxm⟩, _⟩ := hs x hx.1
          have hld : l ≠ d := fun he => hx.2 (he ▸ hxl)
          have hmd : m ≠ d := fun he => hx.2 (he ▸ hxm)
          refine ⟨l, Finset.mem_erase.mpr ⟨hld,hl⟩, m, Finset.mem_erase.mpr ⟨hmd,hm⟩, ?_, hxl,hxm⟩
          intro he
          exact hld (eq_join_of_two_points (hA.2 l hl).1 (hA.2 l hl).2
            (he.symm ▸ (hB.2 m hm).2) hab))
    have hn : 0 < n := (Finset.card_pos.mpr ⟨d,hd.1⟩).trans_le hA.1
    have hcount : (A.erase d).card * (B.erase d).card + C.card ≤ n*n := by
      rw [Finset.card_erase_of_mem hd.1, Finset.card_erase_of_mem hd.2]
      have h1 : (A.card-1)*(B.card-1) ≤ (n-1)*(n-1) :=
        Nat.mul_le_mul (Nat.sub_le_sub_right hA.1 1) (Nat.sub_le_sub_right hB.1 1)
      have h2 : (n-1)*(n-1) + n ≤ n*n := by
        calc
          (n-1)*(n-1) + n ≤ (n-1)*n + n :=
            Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) n
          _ = n*n := by
            rw [← Nat.succ_mul]
            change (n-1+1)*n = n*n
            rw [Nat.sub_add_cancel hn]
      exact (Nat.add_le_add h1 hC.1).trans h2
    have hcover : S ⊆ W ∪ U := by
      intro x hx
      by_cases hxd : x ∈ d
      · exact Or.inr ⟨hx,hxd⟩
      · exact Or.inl ⟨hx,hxd⟩
    exact ((Set.encard_le_encard hcover).trans (Set.encard_union_le W U)).trans
      ((add_le_add hw hu).trans (by exact_mod_cast hcount))
  · have h : S.encard ≤ ((A.card * B.card : ℕ) : ℕ∞) :=
      count_pairs S A B (fun l hl => (hA.2 l hl).1) (fun l hl => (hB.2 l hl).1) (by
        intro x hx
        obtain ⟨⟨l, hl, hxl⟩, ⟨m, hm, hxm⟩, _⟩ := hs x hx
        refine ⟨l,hl,m,hm,?_,hxl,hxm⟩
        intro he
        have hld : l = d := eq_join_of_two_points (hA.2 l hl).1
          (hA.2 l hl).2 (he.symm ▸ (hB.2 m hm).2) hab
        exact hd ⟨hld ▸ hl, (he.symm.trans hld) ▸ hm⟩)
    exact h.trans (by exact_mod_cast Nat.mul_le_mul hA.1 hB.1)

/-- Any noncollinear family of pencil centers has three centers
to which the split applies. No distinctness across all labels is needed
for this quadratic bound. -/
theorem family_quadratic {ι : Type*} (p : ι → P)
    (L : ι → Finset (AffineSubspace k P)) (n : ℕ)
    (hnc : ¬ Collinear k (Set.range p))
    (hL : ∀ i, (L i).card ≤ n ∧ ∀ l ∈ L i, Module.finrank k l.direction = 1 ∧ p i ∈ l) :
    {x : P | ∀ i, Covers (L i) x}.encard ≤ ((n*n : ℕ) : ℕ∞) := by
  classical
  have hN : Nonempty ι := by
    by_contra h
    exact hnc ((collinear_empty k P).subset (by
      rintro _ ⟨i, _⟩
      exact (h ⟨i⟩).elim))
  have hpair : ∃ i j, p i ≠ p j := by
    by_contra! h
    obtain ⟨i⟩ := hN
    exact hnc ((collinear_singleton k (p i)).subset (by
      rintro _ ⟨j,rfl⟩
      exact Set.mem_singleton_iff.mpr (h j i)))
  obtain ⟨i,j,hij⟩ := hpair
  have hbase : Collinear k (line[k,p i,p j] : Set P) := by
    rw [collinear_iff_finrank_le_one, ← direction_affineSpan,
      AffineSubspace.affineSpan_coe, direction_affineSpan]
    exact (collinear_pair k (p i) (p j)).finrank_le_one
  have hthird : ∃ u, p u ∉ line[k,p i,p j] := by
    by_contra! h
    exact hnc (hbase.subset (by rintro _ ⟨u,rfl⟩; exact h u))
  obtain ⟨u,hu⟩ := hthird
  exact three_pencils_quadratic (p i) (p j) (p u) hij hu (L i) (L j) (L u) n
    (hL i) (hL j) (hL u) _ (fun x hx => ⟨hx i,hx j,hx u⟩)

#print axioms three_pencils_quadratic
#print axioms family_quadratic
end PencilSplit
