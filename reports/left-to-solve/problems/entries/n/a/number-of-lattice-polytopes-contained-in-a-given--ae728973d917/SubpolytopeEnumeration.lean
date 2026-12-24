import Mathlib.Analysis.Convex.Hull
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max

namespace SignalY.SubpolytopeEnumeration
open Set

section Affine
variable {E F : Type*} [AddCommGroup E] [Module ℝ E]
  [AddCommGroup F] [Module ℝ F]

/-- The convex hull transports exactly, even before any lattice is specified. -/
theorem hull_reading_iff (f : E ≃ᵃ[ℝ] F) (B : Set E) (x : E) :
    f x ∈ convexHull ℝ (f '' B) ↔ x ∈ convexHull ℝ B := by
  change f x ∈ convexHull ℝ (f.toAffineMap '' B) ↔ x ∈ convexHull ℝ B
  rw [← f.toAffineMap.image_convexHull]
  change f x ∈ f '' convexHull ℝ B ↔ x ∈ convexHull ℝ B
  constructor
  · rintro ⟨y, hy, he⟩
    exact f.injective he ▸ hy
  · exact fun hx => ⟨x, hx, rfl⟩

/-- Closure is checked against the same carrier, not the ambient lattice of a new chart. -/
theorem closed_reading_iff (f : E ≃ᵃ[ℝ] F) (S B : Set E) :
    (∀ x ∈ S, x ∈ convexHull ℝ B → x ∈ B) ↔
    (∀ y ∈ f '' S, y ∈ convexHull ℝ (f '' B) → y ∈ f '' B) := by
  constructor
  · intro h y hy hH
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨x, h x hx ((hull_reading_iff f B x).mp hH), rfl⟩
  · intro h x hx hH
    obtain ⟨z, hz, he⟩ := h (f x) ⟨x,hx,rfl⟩ ((hull_reading_iff f B x).mpr hH)
    exact f.injective he ▸ hz
end Affine

section Finite
variable {α : Type*} [DecidableEq α]
variable (S : Finset α) (good : Finset α → Prop) [DecidablePred good]
variable (parent : Finset α → Finset α)

/-- Each candidate is a single deletion from the current closed set. -/
def children (B : Finset α) : Finset (Finset α) :=
  (B.image fun x => B.erase x).filter fun C => good C ∧ parent C = B

theorem child_iff (B C : Finset α) :
    C ∈ children good parent B ↔
      (∃ x ∈ B, C = B.erase x) ∧ good C ∧ parent C = B := by
  simp only [children, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨x,hx,he⟩, hg,hp⟩
    exact ⟨⟨x,hx,he.symm⟩,hg,hp⟩
  · rintro ⟨⟨x,hx,he⟩, hg,hp⟩
    exact ⟨⟨x,hx,he.symm⟩,hg,hp⟩

theorem child_card {B C : Finset α} (h : C ∈ children good parent B) :
    C.card + 1 = B.card := by
  obtain ⟨⟨x,hx,rfl⟩,_,_⟩ := (child_iff good parent B C).mp h
  rw [Finset.card_erase_of_mem hx]
  have := Finset.card_pos.mpr ⟨x,hx⟩
  omega

theorem child_unique_parent {B D C : Finset α}
    (hB : C ∈ children good parent B) (hD : C ∈ children good parent D) : B = D :=
  ((child_iff good parent B C).mp hB).2.2.symm.trans
    ((child_iff good parent D C).mp hD).2.2

theorem candidate_budget (B : Finset α) :
    (children good parent B).card ≤ B.card :=
  (Finset.card_filter_le _ _).trans Finset.card_image_le

/-- Finite levels, never generate arbitrary subsets as candidate outputs. -/
def level : ℕ → Finset (Finset α)
  | 0 => {S}
  | k+1 => (level k).biUnion (children good parent)

variable (hroot : good S)
variable (hsub : ∀ B, good B → B ⊆ S)
variable (hstep : ∀ B, good B → B ≠ S →
  ∃ x ∈ S, x ∉ B ∧ parent B = insert x B ∧ good (parent B))

include hroot hsub hstep

/-- Every good set occurs at its exact deletion depth; no other sets occur. -/
theorem level_iff (k : ℕ) (C : Finset α) :
    C ∈ level S good parent k ↔ good C ∧ C.card + k = S.card := by
  induction k generalizing C with
  | zero =>
    simp only [level, Finset.mem_singleton, Nat.add_zero]
    constructor
    · rintro rfl
      exact ⟨hroot,rfl⟩
    · rintro ⟨hg,hc⟩
      exact Finset.eq_of_subset_of_card_le (hsub C hg) (by omega)
  | succ k ih =>
    simp only [level, Finset.mem_biUnion]
    constructor
    · rintro ⟨B,hB,hC⟩
      have hb := (ih B).mp hB
      have hc := child_card good parent hC
      exact ⟨((child_iff good parent B C).mp hC).2.1, by omega⟩
    · rintro ⟨hg,hc⟩
      have hn : C ≠ S := by
        intro he
        rw [he] at hc
        omega
      obtain ⟨x,hxS,hx,hp,hgP⟩ := hstep C hg hn
      have hpc : (parent C).card = C.card + 1 := by
        rw [hp, Finset.card_insert_of_notMem hx]
      refine ⟨parent C,(ih _).mpr ⟨hgP,by omega⟩, ?_⟩
      apply (child_iff good parent _ _).mpr
      exact ⟨⟨x,by rw [hp]; simp,by rw [hp]; simp [hx]⟩,hg,rfl⟩

theorem levels_disjoint (k l : ℕ) (C : Finset α)
    (hk : C ∈ level S good parent k) (hl : C ∈ level S good parent l) : k = l := by
  have h1 := (level_iff S good parent hroot hsub hstep k C).mp hk
  have h2 := (level_iff S good parent hroot hsub hstep l C).mp hl
  omega

theorem exact_recovery (C : Finset α) (hg : good C) :
    C ∈ level S good parent (S.card-C.card) := by
  have hc := Finset.card_le_card (hsub C hg)
  exact (level_iff S good parent hroot hsub hstep _ _).mpr ⟨hg,by omega⟩

omit hroot hsub hstep

-- Counting bound independent of a particular enumeration order.
omit [DecidableEq α] in
theorem upper_count :
    (S.powerset.filter good).card ≤ 2 ^ S.card := by
  calc
    _ ≤ S.powerset.card := Finset.card_filter_le _ _
    _ = _ := Finset.card_powerset _

/-- A family of optional addresses yields exponentially many distinct good outputs
if adjoining any selection to the fixed full-span base preserves admission. -/
theorem optional_count (A B : Finset α) (hd : Disjoint A B)
    (hgood : ∀ C ⊆ B, good (A ∪ C)) (hab : A ∪ B ⊆ S) :
    2 ^ B.card ≤ (S.powerset.filter good).card := by
  let f := fun C : Finset α => A ∪ C
  have hi : Set.InjOn f (B.powerset : Set (Finset α)) := by
    intro C hC D hD he
    change A ∪ C = A ∪ D at he
    have hc := Finset.mem_powerset.mp hC
    have hd' := Finset.mem_powerset.mp hD
    ext x
    constructor
    · intro hx
      have hxA : x ∉ A := fun ha => Finset.disjoint_left.mp hd ha (hc hx)
      have hu : x ∈ A ∪ D := by rw [← he]; exact Finset.mem_union_right _ hx
      exact (Finset.mem_union.mp hu).resolve_left hxA
    · intro hx
      have hxA : x ∉ A := fun ha => Finset.disjoint_left.mp hd ha (hd' hx)
      have hu : x ∈ A ∪ C := by rw [he]; exact Finset.mem_union_right _ hx
      exact (Finset.mem_union.mp hu).resolve_left hxA
  have hm : B.powerset.image f ⊆ S.powerset.filter good := by
    intro C hC
    obtain ⟨D,hD,rfl⟩ := Finset.mem_image.mp hC
    have hDB := Finset.mem_powerset.mp hD
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      ((Finset.union_subset_union (fun _ h => h) hDB).trans hab),hgood D hDB⟩
  calc
    2 ^ B.card = B.powerset.card := (Finset.card_powerset _).symm
    _ = (B.powerset.image f).card := (Finset.card_image_of_injOn hi).symm
    _ ≤ _ := Finset.card_le_card hm

end Finite
end SignalY.SubpolytopeEnumeration

#print axioms SignalY.SubpolytopeEnumeration.hull_reading_iff
#print axioms SignalY.SubpolytopeEnumeration.closed_reading_iff
#print axioms SignalY.SubpolytopeEnumeration.child_iff
#print axioms SignalY.SubpolytopeEnumeration.child_card
#print axioms SignalY.SubpolytopeEnumeration.child_unique_parent
#print axioms SignalY.SubpolytopeEnumeration.candidate_budget
#print axioms SignalY.SubpolytopeEnumeration.level_iff
#print axioms SignalY.SubpolytopeEnumeration.levels_disjoint
#print axioms SignalY.SubpolytopeEnumeration.exact_recovery
#print axioms SignalY.SubpolytopeEnumeration.upper_count
#print axioms SignalY.SubpolytopeEnumeration.optional_count
