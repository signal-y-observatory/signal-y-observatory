import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The short-relation count in Bateman–Katz, Lemma 5.6. A sparse
relation lives in the kernel of the original coordinate reading.
A basis of the span of sparse relations bounds the union of their
supports; tuples having repeated, cancelling coordinates must be
accounted for separately from injective signed tuples. -/
namespace SparseRelationSupport

open Finset Module
open scoped Classical

noncomputable section

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

def active {d : ℕ} (c : Fin d → F) : Finset (Fin d) :=
  univ.filter (fun i => c i ≠ 0)

def zeroOutside {d : ℕ} (U : Finset (Fin d)) : Submodule F (Fin d → F) where
  carrier := {c | ∀ i ∉ U, c i = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb i hi
    change a i+b i=0
    rw [ha i hi,hb i hi,add_zero]
  smul_mem' := by
    intro a c hc i hi
    change a*c i=0
    rw [hc i hi,mul_zero]

/-- Every relation supported on at most r original addresses is confined
to one set of at most r*k addresses when the relation space has rank k. -/
theorem common_support {d r k : ℕ} (W : Submodule F (Fin d → F))
    (hk : finrank F W ≤ k) :
    ∃ U : Finset (Fin d), U.card ≤ r*k ∧
      ∀ c ∈ W, (active c).card ≤ r → active c ⊆ U := by
  classical
  let S : Set (Fin d → F) := {c | c ∈ W ∧ (active c).card ≤ r}
  obtain ⟨T,hT,hcard,hspan,hli⟩ :=
    Submodule.exists_finset_span_eq_linearIndepOn F S
  have hWS : Submodule.span F S ≤ W := Submodule.span_le.mpr (fun c hc => hc.1)
  have hTsize : T.card ≤ k := by
    rw [hcard]
    exact (Submodule.finrank_mono hWS).trans hk
  let U := T.biUnion active
  have hUcard : U.card ≤ r*k := calc
    _ ≤ T.card*r := card_biUnion_le_card_mul _ _ _ fun c hc => (hT hc).2
    _ ≤ k*r := Nat.mul_le_mul_right _ hTsize
    _ = _ := Nat.mul_comm _ _
  have hzero : Submodule.span F (T : Set (Fin d → F)) ≤ zeroOutside U := by
    apply Submodule.span_le.mpr
    intro x hx i hi
    by_contra hne
    exact hi (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨mem_univ _,hne⟩⟩)
  rw [hspan] at hzero
  refine ⟨U,hUcard,?_⟩
  intro c hc hs i hi
  have hcz := hzero (Submodule.subset_span (show c ∈ S from ⟨hc,hs⟩))
  change ∀ j ∉ U, c j=0 at hcz
  by_contra hnot
  exact (mem_filter.mp hi).2 (hcz i hnot)

/-- Reading the weighted displacement against the original vectors. -/
def read {d : ℕ} (v : Fin d → V) : (Fin d → F) →ₗ[F] V where
  toFun c := ∑ i, c i • v i
  map_add' a b := by simp [Pi.add_apply,add_smul,sum_add_distrib]
  map_smul' a b := by simp [Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum]

theorem read_range {d : ℕ} (v : Fin d → V) :
    LinearMap.range (read (F := F) v) = Submodule.span F (Set.range v) := by
  apply le_antisymm
  · rintro x ⟨c,rfl⟩
    change (∑ i, c i • v i) ∈ Submodule.span F (Set.range v)
    apply Submodule.sum_mem
    intro i hi
    exact (Submodule.span F (Set.range v)).smul_mem (c i) (Submodule.subset_span ⟨i,rfl⟩)
  · apply Submodule.span_le.mpr
    rintro x ⟨i,rfl⟩
    refine ⟨fun j => if j=i then 1 else 0,?_⟩
    change (∑ j, (if j=i then (1:F) else 0) • v j)=v i
    simp

theorem nullity {d : ℕ} (v : Fin d → V) :
    finrank F (LinearMap.ker (read (F := F) v)) =
      d - finrank F (Submodule.span F (Set.range v)) := by
  have h := LinearMap.finrank_range_add_finrank_ker (read (F := F) v)
  rw [read_range] at h
  have hd : finrank F (Fin d → F) = d := by simp
  rw [hd] at h
  omega

/-- Compress a tuple into coefficients at the original addresses. -/
def coeff {d r : ℕ} (w : Fin r → F) (a : Fin r → Fin d) : Fin d → F :=
  fun i => ∑ j, if a j=i then w j else 0

theorem coeff_at_used {d r : ℕ} (w : Fin r → F) (a : Fin r → Fin d)
    (ha : Function.Injective a) (j : Fin r) :
    coeff w a (a j) = w j := by
  unfold coeff
  rw [Finset.sum_eq_single j]
  · simp
  · intro i hi hij
    have hne : a i≠a j := fun he => hij (ha he)
    simp [hne]
  · simp

theorem coeff_active {d r : ℕ} (w : Fin r → F) (a : Fin r → Fin d)
    (ha : Function.Injective a) (hw : ∀ j, w j≠0) :
    active (coeff w a) = univ.image a := by
  ext i
  constructor
  · intro hi
    by_contra hnot
    have hz : coeff w a i=0 := by
      unfold coeff
      apply sum_eq_zero
      intro j hj
      have hn : a j≠i := fun he => hnot (mem_image.mpr ⟨j,hj,he⟩)
      simp [hn]
    exact (mem_filter.mp hi).2 hz
  · intro hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact mem_filter.mpr ⟨mem_univ _,by rw [coeff_at_used w a ha j]; exact hw j⟩

theorem coeff_read {d r : ℕ} (v : Fin d → V) (w : Fin r → F)
    (a : Fin r → Fin d) :
    read v (coeff w a) = ∑ j, w j • v (a j) := by
  change (∑ i, (∑ j, if a j=i then w j else 0) • v i) = _
  simp only [Finset.sum_smul]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [sum_eq_single (a j)]
  · simp
  · intro i hi hi'
    simp [Ne.symm hi']
  · simp

/-- Repeated addresses may cancel. The active coefficient support is
always contained in the tuple's actual address image. -/
theorem coeff_active_subset {d r : ℕ} (w : Fin r → F) (a : Fin r → Fin d) :
    active (coeff w a) ⊆ univ.image a := by
  intro i hi
  by_contra hnot
  have hz : coeff w a i=0 := by
    unfold coeff
    apply sum_eq_zero
    intro j hj
    have hn : a j≠i := fun he => hnot (mem_image.mpr ⟨j,hj,he⟩)
    simp [hn]
  exact (mem_filter.mp hi).2 hz

/-- If a used address has zero net coefficient, it has two distinct
original occurrences. Such addresses are not controlled by nullity. -/
theorem canceled_repeated {d r : ℕ} (w : Fin r → F) (a : Fin r → Fin d)
    (hw : ∀ j, w j≠0) {i : Fin d}
    (hi : i ∈ univ.image a) (hz : i ∉ active (coeff w a)) :
    ∃ j k, j≠k ∧ a j=i ∧ a k=i := by
  obtain ⟨j,_,hj⟩ := mem_image.mp hi
  by_contra hn
  have hcz : coeff w a i=0 := by
    by_contra he
    exact hz (mem_filter.mpr ⟨mem_univ _,he⟩)
  have he : coeff w a i=w j := by
    unfold coeff
    rw [Finset.sum_eq_single j]
    · simp [hj]
    · intro k hk hkj
      have hk' : a k≠i := fun hki => hn ⟨j,k,Ne.symm hkj,hj,hki⟩
      simp [hk']
    · simp
  exact hw j (he.symm.trans hcz)

/-- Charge each distinct active address once, and each canceled address
twice. The disjoint fibers are subsets of the original tuple positions. -/
theorem canceled_budget {d r : ℕ} (w : Fin r → F) (a : Fin r → Fin d)
    (hw : ∀ j, w j≠0) :
    (active (coeff w a)).card+2*((univ.image a)\active (coeff w a)).card ≤ r := by
  classical
  let S := univ.image a
  let T := active (coeff w a)
  let C := S\T
  let fiber (i : Fin d) := (univ : Finset (Fin r)).filter (fun j => a j=i)
  have hT : T ⊆ S := coeff_active_subset w a
  have hpair : (S : Set (Fin d)).PairwiseDisjoint fiber := by
    intro i hi k hk hik
    change Disjoint (fiber i) (fiber k)
    rw [disjoint_left]
    intro j h1 h2
    exact hik ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  have hsum : (∑ i ∈ S, (fiber i).card) ≤ r := by
    rw [← card_biUnion hpair]
    exact (card_le_card (subset_univ _)).trans (by simp)
  have hactive : T.card ≤ ∑ i ∈ T, (fiber i).card := by
    calc
      _ = ∑ _i ∈ T, 1 := by simp
      _ ≤ _ := sum_le_sum fun i hi => by
        obtain ⟨j,hj,he⟩ := mem_image.mp (hT hi)
        exact card_pos.mpr ⟨j,mem_filter.mpr ⟨hj,he⟩⟩
  have hcancel : 2*C.card ≤ ∑ i ∈ C, (fiber i).card := by
    calc
      _ = ∑ _i ∈ C, 2 := by simp [mul_comm]
      _ ≤ _ := sum_le_sum fun i hi => by
        obtain ⟨hiS,hiT⟩ := mem_sdiff.mp hi
        obtain ⟨j,k,hjk,hj,hk⟩ := canceled_repeated w a hw hiS hiT
        have hsub : ({j,k} : Finset (Fin r)) ⊆ fiber i := by
          intro b hb
          rcases mem_insert.mp hb with rfl | hb
          · exact mem_filter.mpr ⟨mem_univ _,hj⟩
          · have he := mem_singleton.mp hb
            subst b
            exact mem_filter.mpr ⟨mem_univ _,hk⟩
        simpa [hjk] using card_le_card hsub
  have hdis : Disjoint T C := by
    rw [disjoint_left]
    intro i hi hci
    exact (mem_sdiff.mp hci).2 hi
  have he : T ∪ C = S := by
    ext i
    constructor
    · intro hi
      rcases mem_union.mp hi with ht | hc
      · exact hT ht
      · exact (mem_sdiff.mp hc).1
    · intro hi
      by_cases hh : i∈T
      · exact mem_union_left _ hh
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hi,hh⟩)
  change T.card+2*C.card ≤ r
  have htotal : (∑ i ∈ T, (fiber i).card)+(∑ i ∈ C, (fiber i).card)
      = ∑ i ∈ S, (fiber i).card := by rw [← sum_union hdis,he]
  omega

/-- This is the precise support statement for all signed tuples, even
when addresses repeat. Active positions lie in the common sparse
support; canceled positions consume at least two tuple entries. -/
theorem all_tuple_support {d r : ℕ} (v : Fin d → V) (w : Fin r → F)
    (hw : ∀ j, w j≠0) :
    ∃ U : Finset (Fin d),
      U.card ≤ r*(d-finrank F (Submodule.span F (Set.range v))) ∧
      ∀ a : Fin r → Fin d, (∑ j, w j • v (a j))=0 →
        active (coeff w a) ⊆ U ∧
        ∀ i ∈ univ.image a, i ∉ active (coeff w a) →
          ∃ j k, j≠k ∧ a j=i ∧ a k=i := by
  let W := LinearMap.ker (read (F := F) v)
  have hk : finrank F W ≤ d-finrank F (Submodule.span F (Set.range v)) :=
    (nullity (F := F) v).le
  obtain ⟨U,hU,hall⟩ := common_support (r := r) W hk
  refine ⟨U,hU,?_⟩
  intro a ha
  have hc : coeff w a ∈ W := by
    change read v (coeff w a)=0
    exact (coeff_read v w a).trans ha
  have hlen : (active (coeff w a)).card ≤ r :=
    (card_le_card (coeff_active_subset w a)).trans (card_image_le.trans (by simp))
  exact ⟨hall _ hc hlen,fun i hi hnot => canceled_repeated w a hw hi hnot⟩

/-- The ordered distinct-address tuples satisfying the given nonzero
signed relation. This is not the full even energy with repetitions. -/
def tuples {d r : ℕ} (v : Fin d → V) (w : Fin r → F) : Finset (Fin r → Fin d) :=
  univ.filter (fun a => Function.Injective a ∧ (∑ j, w j • v (a j))=0)

/-- Each injective tuple of a fixed nonzero coefficient pattern is
counted at most once, using its original addresses in the common support. -/
theorem distinct_tuple_bound {d r : ℕ} (v : Fin d → V) (w : Fin r → F)
    (hw : ∀ j, w j≠0) :
    (tuples v w).card ≤ (r*(d-finrank F (Submodule.span F (Set.range v))))^r := by
  let W := LinearMap.ker (read (F := F) v)
  let k := d-finrank F (Submodule.span F (Set.range v))
  have hk : finrank F W ≤ k := (nullity (F := F) v).le
  obtain ⟨U,hU,hall⟩ := common_support (r := r) W hk
  have hmem (a : Fin r → Fin d) (ha : a ∈ tuples v w) (j : Fin r) : a j ∈ U := by
    obtain ⟨hinj,he⟩ := (mem_filter.mp ha).2
    have hc : coeff w a ∈ W := by
      change read v (coeff w a)=0
      exact (coeff_read v w a).trans he
    have hlen : (active (coeff w a)).card ≤ r := by
      rw [coeff_active w a hinj hw]
      exact card_image_le.trans (by simp)
    have hh := hall _ hc hlen
    apply hh
    rw [coeff_active w a hinj hw]
    exact mem_image.mpr ⟨j,mem_univ _,rfl⟩
  let f : {a : Fin r → Fin d // a ∈ tuples v w} → (Fin r → {i : Fin d // i ∈ U}) :=
    fun a j => ⟨a.val j,hmem a.val a.property j⟩
  have hf : Function.Injective f := by
    intro a b he
    apply Subtype.ext
    funext j
    exact congrArg Subtype.val (congrFun he j)
  have hcard := Fintype.card_le_of_injective f hf
  have hbound : (tuples v w).card ≤ U.card^r := by simpa using hcard
  exact hbound.trans (Nat.pow_le_pow_left hU r)

#print axioms canceled_budget
#print axioms all_tuple_support
#print axioms common_support
#print axioms nullity
#print axioms distinct_tuple_bound

end
end SparseRelationSupport
