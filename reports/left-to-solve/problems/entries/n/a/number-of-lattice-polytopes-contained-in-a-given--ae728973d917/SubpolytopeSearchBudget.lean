import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

namespace SignalY.SubpolytopeSearchBudget
open Set
open scoped BigOperators

section Parent
variable {ι : Type*} [LinearOrder ι]
variable (S : Finset ι) (good : Finset ι → Prop) [DecidablePred good]

/-- A fixed address order selects a parent without choosing a metric. -/
def insertions (B : Finset ι) : Finset ι :=
  (S \ B).filter fun x => good (insert x B)

theorem insertion_iff (B : Finset ι) (x : ι) :
    x ∈ insertions S good B ↔ x ∈ S ∧ x ∉ B ∧ good (insert x B) := by
  simp [insertions, and_assoc]

def canonicalParent (B : Finset ι) : Finset ι :=
  if h : (insertions S good B).Nonempty then
    insert ((insertions S good B).min' h) B
  else B

theorem root_fixed : canonicalParent S good S = S := by
  simp [canonicalParent,insertions]

theorem parent_step (B : Finset ι)
    (h : ∃ x ∈ S, x ∉ B ∧ good (insert x B)) :
    ∃ x ∈ S, x ∉ B ∧ canonicalParent S good B = insert x B ∧
      good (canonicalParent S good B) := by
  obtain ⟨x,hxS,hxB,hg⟩ := h
  have hh : (insertions S good B).Nonempty :=
    ⟨x,(insertion_iff S good B x).mpr ⟨hxS,hxB,hg⟩⟩
  let y := (insertions S good B).min' hh
  have hy := (insertion_iff S good B y).mp (Finset.min'_mem _ hh)
  have hp : canonicalParent S good B = insert y B := by
    simp [canonicalParent,hh,y]
  exact ⟨y,hy.1,hy.2.1,hp,hp.symm ▸ hy.2.2⟩

theorem first_admitted (B : Finset ι) (h : (insertions S good B).Nonempty) :
    ∀ x ∈ insertions S good B, (insertions S good B).min' h ≤ x :=
  fun x hx => Finset.min'_le _ x hx

/-- The hypotheses of the previously checked exact-depth parent tree. -/
theorem parent_gate
    (hadd : ∀ B, good B → B ≠ S → ∃ x ∈ S, x ∉ B ∧ good (insert x B))
    (B : Finset ι) (hg : good B) (hne : B ≠ S) :
    ∃ x ∈ S, x ∉ B ∧ canonicalParent S good B = insert x B ∧
      good (canonicalParent S good B) :=
  parent_step S good B (hadd B hg hne)

def childAddresses (B : Finset ι) : Finset ι :=
  B.filter fun x => good (B.erase x) ∧ canonicalParent S good (B.erase x) = B

theorem child_address_iff (B : Finset ι) (x : ι) :
    x ∈ childAddresses S good B ↔
      x ∈ B ∧ good (B.erase x) ∧ canonicalParent S good (B.erase x) = B := by
  simp [childAddresses]

theorem deletion_injective (B : Finset ι) :
    Set.InjOn (fun x => B.erase x) (B : Set ι) := by
  intro x hx y hy he
  change B.erase x = B.erase y at he
  by_contra hxy
  have h : x ∈ B.erase y := Finset.mem_erase.mpr ⟨hxy,hx⟩
  rw [← he] at h
  exact Finset.notMem_erase x B h

theorem child_count (B : Finset ι) :
    ((childAddresses S good B).image fun x => B.erase x).card ≤ B.card :=
  Finset.card_image_le.trans (Finset.card_filter_le _ _)

end Parent

section Costs
variable {ι : Type*} [DecidableEq ι]
variable (S : Finset ι)

/-- Charge one initial admission test plus one test for every outside address.
This charges a complete parent scan even when the actual algorithm stops early. -/
def candidateCharge (C : Finset ι) : ℕ := 1 + (S \ C).card

def nodeCharge (B : Finset ι) : ℕ := ∑ x ∈ B, candidateCharge S (B.erase x)

theorem outside_budget (C : Finset ι) : (S \ C).card ≤ S.card :=
  Finset.card_le_card Finset.sdiff_subset

theorem candidate_budget (C : Finset ι) :
    candidateCharge S C ≤ S.card + 1 := by
  have h := outside_budget S C
  unfold candidateCharge
  omega

/-- Complete scan cost in terms of the exact current cardinality. -/
theorem candidate_exact {B : Finset ι} (hB : B ⊆ S) {x : ι} (hx : x ∈ B) :
    candidateCharge S (B.erase x) = S.card - B.card + 2 := by
  have hsub : B.erase x ⊆ S := (Finset.erase_subset x B).trans hB
  have hc : B.card ≤ S.card := Finset.card_le_card hB
  have hp : 0 < B.card := Finset.card_pos.mpr ⟨x,hx⟩
  rw [candidateCharge, Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem hx]
  omega

theorem node_exact {B : Finset ι} (hB : B ⊆ S) :
    nodeCharge S B = B.card * (S.card - B.card + 2) := by
  unfold nodeCharge
  calc
    _ = ∑ _ ∈ B, (S.card - B.card + 2) :=
      Finset.sum_congr rfl (fun x hx => candidate_exact S hB hx)
    _ = _ := by simp

theorem node_budget {B : Finset ι} (hB : B ⊆ S) :
    nodeCharge S B ≤ S.card * (S.card + 1) := by
  unfold nodeCharge
  calc
    _ ≤ ∑ _ ∈ B, (S.card+1) := Finset.sum_le_sum (fun x _ => candidate_budget S (B.erase x))
    _ = B.card * (S.card+1) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (Finset.card_le_card hB)

/-- Every output is scanned once; the theorem charges the entire output family. -/
def totalAdmission (outputs : Finset (Finset ι)) : ℕ :=
  ∑ B ∈ outputs, nodeCharge S B

theorem total_admission_bound (outputs : Finset (Finset ι)) (h : ∀ B ∈ outputs, B ⊆ S) :
    totalAdmission S outputs ≤ outputs.card * (S.card * (S.card+1)) := by
  unfold totalAdmission
  calc
    _ ≤ ∑ _ ∈ outputs, S.card * (S.card+1) :=
      Finset.sum_le_sum (fun B hB => node_budget S (h B hB))
    _ = _ := by simp

/-- Charge at most m hull-membership tests and one exact span test per admission. -/
def hullCharge (outputs : Finset (Finset ι)) : ℕ :=
  S.card * totalAdmission S outputs

theorem total_hull_bound (outputs : Finset (Finset ι)) (h : ∀ B ∈ outputs, B ⊆ S) :
    hullCharge S outputs ≤ S.card * (outputs.card * (S.card * (S.card+1))) :=
  Nat.mul_le_mul_left _ (total_admission_bound S outputs h)

/-- Account for one input/root gate as well, independently of traversal. -/
theorem total_with_root (outputs : Finset (Finset ι)) (h : ∀ B ∈ outputs, B ⊆ S) :
    1 + totalAdmission S outputs ≤ 1 + outputs.card * (S.card * (S.card+1)) :=
  Nat.add_le_add_left (total_admission_bound S outputs h) 1

end Costs

section Geometry
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Hull membership is precisely one finite linear feasibility system:
one nonnegative weight per original retained site, with sum one. -/
theorem exact_hull_feasibility (B : Finset E) (x : E) :
    x ∈ convexHull ℝ (B : Set E) ↔
    ∃ w : E → ℝ, (∀ y ∈ B, 0 ≤ w y) ∧
      (∑ y ∈ B, w y = 1) ∧ ∑ y ∈ B, w y • y = x :=
  Finset.mem_convexHull'

/-- Under subset admission, the span gate is equivalent to checking all original sites. -/
theorem exact_span_gate {S B : Finset E} (hB : B ⊆ S) :
    affineSpan ℝ (B : Set E) = affineSpan ℝ (S : Set E) ↔
    ∀ x ∈ S, x ∈ affineSpan ℝ (B : Set E) := by
  constructor
  · intro h x hx
    rw [h]
    exact subset_affineSpan ℝ _ hx
  · intro h
    exact le_antisymm (affineSpan_mono ℝ (Finset.coe_subset.mpr hB))
      (affineSpan_le.mpr (fun x hx => h x hx))

/-- In coordinates the same feasibility test has one equality per dimension. -/
theorem exact_coordinate_feasibility {d : ℕ} (B : Finset (Fin d → ℝ)) (x : Fin d → ℝ) :
    x ∈ convexHull ℝ (B : Set (Fin d → ℝ)) ↔
    ∃ w : (Fin d → ℝ) → ℝ, (∀ y ∈ B, 0 ≤ w y) ∧
      (∑ y ∈ B, w y = 1) ∧ ∀ i, ∑ y ∈ B, w y * y i = x i := by
  rw [exact_hull_feasibility]
  constructor
  · rintro ⟨w,hpos,hsum,he⟩
    refine ⟨w,hpos,hsum,fun i => ?_⟩
    simpa [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using congrFun he i
  · rintro ⟨w,hpos,hsum,he⟩
    refine ⟨w,hpos,hsum,?_⟩
    ext i
    simpa [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using he i

/-- One shared anchor reduces the span check to equality of two displacement ranks. -/
theorem exact_rank_gate [FiniteDimensional ℝ E] {S B : Finset E}
    (hB : B ⊆ S) {a : E} (ha : a ∈ B) :
    affineSpan ℝ (B : Set E) = affineSpan ℝ (S : Set E) ↔
    Module.finrank ℝ (Submodule.span ℝ ((fun y : E => y - a) '' (B : Set E))) =
      Module.finrank ℝ (Submodule.span ℝ ((fun y : E => y - a) '' (S : Set E))) := by
  have haS := hB ha
  have hdirB : (affineSpan ℝ (B : Set E)).direction =
      Submodule.span ℝ ((fun y : E => y - a) '' (B : Set E)) := by
    rw [direction_affineSpan,vectorSpan_eq_span_vsub_set_right ℝ (show a ∈ (B : Set E) from ha)]
    rfl
  have hdirS : (affineSpan ℝ (S : Set E)).direction =
      Submodule.span ℝ ((fun y : E => y - a) '' (S : Set E)) := by
    rw [direction_affineSpan,vectorSpan_eq_span_vsub_set_right ℝ (show a ∈ (S : Set E) from haS)]
    rfl
  rw [← hdirB,← hdirS]
  constructor
  · intro h
    rw [h]
  · intro h
    have hle : (affineSpan ℝ (B : Set E)).direction ≤ (affineSpan ℝ (S : Set E)).direction :=
      by
        rw [hdirB,hdirS]
        exact Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr hB))
    apply AffineSubspace.ext_of_direction_eq (Submodule.eq_of_le_of_finrank_eq hle h)
    exact ⟨a,subset_affineSpan ℝ _ ha,subset_affineSpan ℝ _ haS⟩

end Geometry
end SignalY.SubpolytopeSearchBudget

#print axioms SignalY.SubpolytopeSearchBudget.insertion_iff
#print axioms SignalY.SubpolytopeSearchBudget.root_fixed
#print axioms SignalY.SubpolytopeSearchBudget.parent_step
#print axioms SignalY.SubpolytopeSearchBudget.first_admitted
#print axioms SignalY.SubpolytopeSearchBudget.parent_gate
#print axioms SignalY.SubpolytopeSearchBudget.child_address_iff
#print axioms SignalY.SubpolytopeSearchBudget.deletion_injective
#print axioms SignalY.SubpolytopeSearchBudget.child_count
#print axioms SignalY.SubpolytopeSearchBudget.outside_budget
#print axioms SignalY.SubpolytopeSearchBudget.candidate_budget
#print axioms SignalY.SubpolytopeSearchBudget.candidate_exact
#print axioms SignalY.SubpolytopeSearchBudget.node_exact
#print axioms SignalY.SubpolytopeSearchBudget.node_budget
#print axioms SignalY.SubpolytopeSearchBudget.total_admission_bound
#print axioms SignalY.SubpolytopeSearchBudget.total_hull_bound
#print axioms SignalY.SubpolytopeSearchBudget.total_with_root
#print axioms SignalY.SubpolytopeSearchBudget.exact_hull_feasibility
#print axioms SignalY.SubpolytopeSearchBudget.exact_span_gate

#print axioms SignalY.SubpolytopeSearchBudget.exact_coordinate_feasibility
#print axioms SignalY.SubpolytopeSearchBudget.exact_rank_gate
