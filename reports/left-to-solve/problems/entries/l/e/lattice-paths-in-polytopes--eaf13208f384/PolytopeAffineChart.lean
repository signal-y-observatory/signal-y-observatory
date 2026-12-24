import PolytopeCoordinatePaths
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rat.BigOperators
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Abel

/-! Real affine chart with rational relative facet data. The exact integer
addresses, translated sites, and original signed basis step alphabet are
transported together. A different alphabet is not the same graph. -/
namespace SignalY.PolytopeAffineChart

open SimpleGraph
open SignalY.PolytopeCoordinatePaths
open SignalY.PolytopeGraphBall (unitStep unit_displacement Ball iso_ball)
open scoped BigOperators

variable {n : ℕ} {ι V : Type*} [AddCommGroup V] [Module ℝ V]

def realPoint (z : Point n) : Fin n → ℝ := fun i => z i

theorem realPoint_injective : Function.Injective (@realPoint n) := by
  intro p q h
  funext i
  have hi := congrFun h i
  change (p i : ℝ) = (q i : ℝ) at hi
  exact_mod_cast hi

theorem realPoint_sub (a b : Point n) :
    realPoint (b-a) = realPoint b - realPoint a := by
  funext i
  simp [realPoint]

theorem realPoint_single (i : Fin n) (s : ℤ) :
    realPoint (Pi.single i s) = Pi.single i (s : ℝ) := by
  classical
  funext j
  by_cases h : j = i
  · subst j; simp [realPoint]
  · simp [realPoint,Pi.single_eq_of_ne h]

theorem standard_expansion (x : Fin n → ℝ) :
    (∑ i, x i • Pi.single i (1 : ℝ)) = x := by
  classical
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [Pi.single_eq_of_ne (Ne.symm hij)]
  · simp

structure Data (n : ℕ) (ι V : Type*) [AddCommGroup V] [Module ℝ V] where
  basis : (Fin n → ℝ) ≃ₗ[ℝ] V
  origin : V
  c : ι → Fin n → ℚ
  b : ι → ℚ
  row : ι → V →ₗ[ℝ] ℝ
  rhs : ι → ℝ
  rowMatch : ∀ j i, row j (basis (Pi.single i (1 : ℝ))) = (c j i : ℝ)
  rhsMatch : ∀ j, rhs j = row j origin + (b j : ℝ)

variable (D : Data n ι V)

def chart (z : Point n) : V := D.origin + D.basis (realPoint z)

theorem chart_injective : Function.Injective (chart D) := by
  intro a b h
  exact realPoint_injective (D.basis.injective (add_left_cancel h))

theorem chart_displacement (a b : Point n) :
    chart D b - chart D a = D.basis (realPoint (b-a)) := by
  rw [realPoint_sub, map_sub]
  unfold chart
  abel

theorem chart_exact_row (z : Point n) (j : ι) :
    D.row j (chart D z) = D.row j D.origin + (rowValue (D.c j) z : ℝ) := by
  have he : D.basis (realPoint z) = ∑ i, (z i : ℝ) • D.basis (Pi.single i (1 : ℝ)) := by
    calc
      _ = D.basis (∑ i, realPoint z i • Pi.single i (1 : ℝ)) := by rw [standard_expansion]
      _ = _ := by simp [map_sum,map_smul,realPoint]
  rw [chart,map_add,he,map_sum]
  congr 1
  simp only [map_smul,smul_eq_mul,D.rowMatch,rowValue,Rat.cast_sum,Rat.cast_mul,Rat.cast_intCast]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem chart_row_iff (z : Point n) (j : ι) :
    D.row j (chart D z) ≤ D.rhs j ↔ rowValue (D.c j) z ≤ D.b j := by
  rw [chart_exact_row,D.rhsMatch,add_le_add_iff_left]
  constructor <;> intro h <;> exact_mod_cast h

def source : Set (Point n) := feasible D.c D.b

def world : Set V :=
  {x | (∃ z : Point n, chart D z = x) ∧ ∀ j, D.row j x ≤ D.rhs j}

theorem chart_membership (z : Point n) : chart D z ∈ world D ↔ z ∈ source D := by
  constructor
  · intro h j
    exact (chart_row_iff D z j).mp (h.2 j)
  · intro h
    exact ⟨⟨z,rfl⟩,fun j => (chart_row_iff D z j).mpr (h j)⟩

theorem chart_image : chart D '' source D = world D := by
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact (chart_membership D z).mpr hz
  · intro h
    obtain ⟨z,rfl⟩ := h.1
    exact ⟨z,(chart_membership D z).mp h,rfl⟩

noncomputable def siteEquiv : source D ≃ world D :=
  Equiv.ofBijective (fun a => ⟨chart D a.val,(chart_membership D a.val).mpr a.property⟩)
    ⟨fun a b h => Subtype.ext (chart_injective D (congrArg Subtype.val h)),by
      intro x
      obtain ⟨z,hz⟩ := x.property.1
      have hm' : chart D z ∈ world D := by rw [hz]; exact x.property
      have hm : z ∈ source D := (chart_membership D z).mp hm'
      exact ⟨⟨z,hm⟩,Subtype.ext hz⟩⟩

theorem site_forward (a : source D) : (siteEquiv D a).val = chart D a.val := rfl

theorem site_reverse (x : world D) : chart D ((siteEquiv D).symm x).val = x.val := by
  rw [← site_forward]
  simp

-- Transported coordinate alphabet: exactly the original ± basis displacements.
def signedStep (a b : V) : Prop :=
  ∃ i : Fin n, ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
    b-a = D.basis (Pi.single i (s : ℝ))

theorem chart_step_iff (a b : Point n) :
    unitStep a b ↔ signedStep D (chart D a) (chart D b) := by
  rw [unit_displacement]
  constructor
  · rintro ⟨i,s,hs,he⟩
    exact ⟨i,s,hs,by rw [chart_displacement,he,realPoint_single]⟩
  · rintro ⟨i,s,hs,he⟩
    rw [chart_displacement,← realPoint_single] at he
    exact ⟨i,s,hs,realPoint_injective (D.basis.injective he)⟩

noncomputable def worldGraph : SimpleGraph (world D) :=
  (unitGraph (source D)).comap (siteEquiv D).symm

noncomputable def chartIso : unitGraph (source D) ≃g worldGraph D where
  toEquiv := siteEquiv D
  map_rel_iff' := by
    intro a b
    change (unitGraph (source D)).Adj ((siteEquiv D).symm (siteEquiv D a))
      ((siteEquiv D).symm (siteEquiv D b)) ↔ _
    simp

theorem world_graph_exact (x y : world D) :
    (worldGraph D).Adj x y ↔ signedStep D x.val y.val := by
  obtain ⟨a,rfl⟩ := (siteEquiv D).surjective x
  obtain ⟨b,rfl⟩ := (siteEquiv D).surjective y
  change unitStep ((siteEquiv D).symm (siteEquiv D a)).val
    ((siteEquiv D).symm (siteEquiv D b)).val ↔
    signedStep D (chart D a.val) (chart D b.val)
  simp only [Equiv.symm_apply_apply]
  exact chart_step_iff D a.val b.val

theorem forward_walk {a b : source D} (w : (unitGraph (source D)).Walk a b) :
    ∃ u : (worldGraph D).Walk (siteEquiv D a) (siteEquiv D b), u.length = w.length :=
  ⟨w.map (chartIso D).toHom,Walk.length_map (chartIso D).toHom w⟩

theorem reverse_walk {x y : world D} (w : (worldGraph D).Walk x y) :
    ∃ u : (unitGraph (source D)).Walk ((siteEquiv D).symm x) ((siteEquiv D).symm y),
      u.length = w.length :=
  ⟨w.map (chartIso D).symm.toHom,Walk.length_map (chartIso D).symm.toHom w⟩

theorem transported_ball (a b : source D) (t : ℕ) :
    b ∈ Ball (unitGraph (source D)) a t ↔
      siteEquiv D b ∈ Ball (worldGraph D) (siteEquiv D a) t :=
  iso_ball _ _ (chartIso D) a b t

theorem transported_connectivity :
    (unitGraph (source D)).Preconnected ↔ (worldGraph D).Preconnected :=
  (chartIso D).preconnected_iff

theorem jump_connectivity :
    (jumpGraph (source D)).Preconnected ↔ (worldGraph D).Preconnected :=
  (polytope_connectivity D.c D.b).trans (transported_connectivity D)

#print axioms realPoint_injective
#print axioms realPoint_sub
#print axioms realPoint_single
#print axioms standard_expansion
#print axioms chart_injective
#print axioms chart_displacement
#print axioms chart_exact_row
#print axioms chart_row_iff
#print axioms chart_membership
#print axioms chart_image
#print axioms site_forward
#print axioms site_reverse
#print axioms chart_step_iff
#print axioms chartIso
#print axioms world_graph_exact
#print axioms forward_walk
#print axioms reverse_walk
#print axioms transported_ball
#print axioms transported_connectivity
#print axioms jump_connectivity

end SignalY.PolytopeAffineChart
