import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Analysis.Convex.Basic

/-! Keep each point's original domain label. Forgetting the label gives its
homogeneous coordinate; overlap relations identify only copies of the same
point in domains which actually contain it. -/

namespace SignalY.AffineGluing
noncomputable section
open Submodule LinearMap

abbrev Pt (n : ℕ) := Fin n → ℝ
abbrev Hom (n : ℕ) := ℝ × Pt n
abbrev Labelled (ι : Type*) (n : ℕ) := ι →₀ Hom n

def mark {ι : Type*} {n : ℕ} (i : ι) (x : Pt n) : Labelled ι n :=
  Finsupp.single i (1,x)

def forget (ι : Type*) (n : ℕ) : Labelled ι n →ₗ[ℝ] Hom n :=
  Finsupp.lsum ℝ (fun _ => LinearMap.id)

def carrier {ι : Type*} {n : ℕ} (A : ι → Set (Pt n)) : Submodule ℝ (Labelled ι n) :=
  span ℝ {v | ∃ i x, x ∈ A i ∧ v = mark i x}

def overlaps {ι : Type*} {n : ℕ} (A : ι → Set (Pt n)) : Submodule ℝ (Labelled ι n) :=
  span ℝ {v | ∃ i j x, x ∈ A i ∧ x ∈ A j ∧ v = mark i x - mark j x}

theorem forget_mark {ι : Type*} {n : ℕ} (i : ι) (x : Pt n) :
    forget ι n (mark i x) = (1,x) := by
  simp [forget,mark,Finsupp.lsum_single]

theorem mark_mem_carrier {ι : Type*} {n : ℕ} {A : ι → Set (Pt n)}
    {i : ι} {x : Pt n} (hx : x ∈ A i) : mark i x ∈ carrier A :=
  subset_span ⟨i,x,hx,rfl⟩

theorem overlap_mem {ι : Type*} {n : ℕ} {A : ι → Set (Pt n)}
    {i j : ι} {x : Pt n} (hi : x ∈ A i) (hj : x ∈ A j) :
    mark i x - mark j x ∈ overlaps A :=
  subset_span ⟨i,j,x,hi,hj,rfl⟩

/-- Identifying witnessed overlaps never introduces a new coordinate relation. -/
theorem overlaps_valid {ι : Type*} {n : ℕ} (A : ι → Set (Pt n)) :
    overlaps A ≤ carrier A ⊓ ker (forget ι n) := by
  apply span_le.mpr
  rintro _ ⟨i,j,x,hi,hj,rfl⟩
  constructor
  · exact (carrier A).sub_mem (mark_mem_carrier hi) (mark_mem_carrier hj)
  · change forget ι n (mark i x - mark j x) = 0
    rw [map_sub,forget_mark,forget_mark,sub_self]

def homogenize {n : ℕ} (f : Pt n →ᵃ[ℝ] ℝ) : Hom n →ₗ[ℝ] ℝ :=
  ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (f 0)).coprod f.linear

theorem homogenize_point {n : ℕ} (f : Pt n →ᵃ[ℝ] ℝ) (x : Pt n) :
    homogenize f (1,x) = f x := by
  simpa [homogenize,LinearMap.coprod_apply,add_comm] using (congrFun f.decomp x).symm

def affineReading {n : ℕ} (L : Hom n →ₗ[ℝ] ℝ) : Pt n →ᵃ[ℝ] ℝ where
  toFun := fun x => L (1,x)
  linear := L.comp (LinearMap.inr ℝ ℝ (Pt n))
  map_vadd' := by
    intro x v
    change L (1,v+x) = L (0,v) + L (1,x)
    rw [← map_add]
    congr 1
    simp

theorem affineReading_eval {n : ℕ} (L : Hom n →ₗ[ℝ] ℝ) (x : Pt n) :
    affineReading L x = L (1,x) := rfl

def readFamily {ι : Type*} {n : ℕ} (f : ι → Pt n →ᵃ[ℝ] ℝ) : Labelled ι n →ₗ[ℝ] ℝ :=
  Finsupp.lsum ℝ (fun i => homogenize (f i))

theorem readFamily_mark {ι : Type*} {n : ℕ} (f : ι → Pt n →ᵃ[ℝ] ℝ) (i : ι) (x : Pt n) :
    readFamily f (mark i x) = f i x := by
  rw [readFamily,mark,Finsupp.lsum_single,homogenize_point]

def compatible {ι : Type*} {n : ℕ} (A : ι → Set (Pt n))
    (f : ι → Pt n →ᵃ[ℝ] ℝ) : Prop :=
  ∀ i j x, x ∈ A i → x ∈ A j → f i x = f j x

def glued {ι : Type*} {n : ℕ} (A : ι → Set (Pt n))
    (f : ι → Pt n →ᵃ[ℝ] ℝ) : Prop :=
  ∃ g : Pt n →ᵃ[ℝ] ℝ, ∀ i x, x ∈ A i → g x = f i x

theorem compatibility_exact {ι : Type*} {n : ℕ} (A : ι → Set (Pt n))
    (f : ι → Pt n →ᵃ[ℝ] ℝ) :
    compatible A f ↔ overlaps A ≤ ker (readFamily f) := by
  constructor
  · intro h
    apply span_le.mpr
    rintro _ ⟨i,j,x,hi,hj,rfl⟩
    change readFamily f (mark i x - mark j x) = 0
    rw [map_sub,readFamily_mark,readFamily_mark,h i j x hi hj,sub_self]
  · intro h i j x hi hj
    have hz := h (overlap_mem (A:=A) hi hj)
    rw [mem_ker,map_sub,readFamily_mark,readFamily_mark] at hz
    exact sub_eq_zero.mp hz

/-- Factor through the exact image and extend only after the kernel gate passes. -/
theorem factor_from_kernel {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (T : V →ₗ[ℝ] W) (F : V →ₗ[ℝ] ℝ)
    (hk : ker T ≤ ker F) : ∃ G : W →ₗ[ℝ] ℝ, G.comp T = F := by
  let Q := (ker T).liftQ F hk
  let R := Q.comp T.quotKerEquivRange.symm.toLinearMap
  obtain ⟨G,hG⟩ := R.exists_extend
  refine ⟨G,?_⟩
  ext x
  have hx : T x ∈ range T := ⟨x,rfl⟩
  have he := DFunLike.congr_fun hG ⟨T x,hx⟩
  change G (T x) = Q (T.quotKerEquivRange.symm ⟨T x,hx⟩) at he
  rw [T.quotKerEquivRange_symm_apply_image x hx] at he
  exact he

set_option maxHeartbeats 1200000 in
theorem gluing_sufficient {ι : Type*} {n : ℕ} (A : ι → Set (Pt n))
    (h : carrier A ⊓ ker (forget ι n) ≤ overlaps A)
    (f : ι → Pt n →ᵃ[ℝ] ℝ) (hf : compatible A f) : glued A f := by
  let P := carrier A
  let T : P →ₗ[ℝ] Hom n := (forget ι n).comp P.subtype
  let F : P →ₗ[ℝ] ℝ := (readFamily f).comp P.subtype
  have hvan : overlaps A ≤ ker (readFamily f) := (compatibility_exact A f).mp hf
  have hk : ker T ≤ ker F := by
    intro v hv
    change readFamily f v.val = 0
    have hv0 : forget ι n v.val = 0 := hv
    have huv : v.val ∈ carrier A ⊓ ker (forget ι n) := ⟨v.2,hv0⟩
    exact hvan (h huv)
  obtain ⟨G,hG⟩ := factor_from_kernel (V := ↥P) (W := Hom n) T F hk
  refine ⟨affineReading G,?_⟩
  intro i x hx
  have hm : mark i x ∈ P := mark_mem_carrier hx
  have hv := DFunLike.congr_fun hG (⟨mark i x,hm⟩ : P)
  change G (forget ι n (mark i x)) = readFamily f (mark i x) at hv
  rw [forget_mark,readFamily_mark] at hv
  exact hv

/-- An unwitnessed linear relation yields a compatible family that cannot glue. -/
theorem missing_relation_obstructs {ι : Type*} {n : ℕ} (A : ι → Set (Pt n))
    {v : Labelled ι n} (hv : v ∈ carrier A ⊓ ker (forget ι n))
    (hm : v ∉ overlaps A) : ∃ f : ι → Pt n →ᵃ[ℝ] ℝ, compatible A f ∧ ¬ glued A f := by
  obtain ⟨F,hF,hO⟩ := (overlaps A).exists_le_ker_of_notMem hm
  let f : ι → Pt n →ᵃ[ℝ] ℝ := fun i => affineReading (F.comp (Finsupp.lsingle i))
  have hfmark (i : ι) (x : Pt n) : f i x = F (mark i x) := rfl
  refine ⟨f,?_,?_⟩
  · intro i j x hi hj
    have hz := hO (overlap_mem (A:=A) hi hj)
    rw [mem_ker,map_sub] at hz
    simpa only [hfmark] using sub_eq_zero.mp hz
  · rintro ⟨g,hg⟩
    have hvan : carrier A ≤ ker (F - (homogenize g).comp (forget ι n)) := by
      apply span_le.mpr
      rintro _ ⟨i,x,hi,rfl⟩
      change F (mark i x) - homogenize g (forget ι n (mark i x)) = 0
      rw [forget_mark,homogenize_point,hg i x hi,hfmark,sub_self]
    have hz := hvan hv.1
    change F v - homogenize g (forget ι n v) = 0 at hz
    have hzero : forget ι n v = 0 := hv.2
    rw [hzero,map_zero,sub_zero] at hz
    exact hF hz

/-- No convexity or finiteness is required; all combinations have finite support. -/
theorem universal_gluing_iff {ι : Type*} {n : ℕ} (A : ι → Set (Pt n)) :
    (∀ f : ι → Pt n →ᵃ[ℝ] ℝ, compatible A f → glued A f) ↔
      carrier A ⊓ ker (forget ι n) = overlaps A := by
  constructor
  · intro h
    apply le_antisymm _ (overlaps_valid A)
    intro v hv
    by_contra hm
    obtain ⟨f,hf,hbad⟩ := missing_relation_obstructs A hv hm
    exact hbad (h f hf)
  · intro h f hf
    exact gluing_sufficient A h.le f hf

theorem original_gluing_criterion {ι : Type*} {n : ℕ} (A : ι → Set (Pt n))
    (_ : ∀ i, Convex ℝ (A i)) :
    (∀ f : ι → Pt n →ᵃ[ℝ] ℝ,
      (∀ i j x, x ∈ A i → x ∈ A j → f i x = f j x) →
      ∃ g : Pt n →ᵃ[ℝ] ℝ, ∀ i x, x ∈ A i → g x = f i x) ↔
        carrier A ⊓ ker (forget ι n) ≤ overlaps A := by
  rw [show (∀ f : ι → Pt n →ᵃ[ℝ] ℝ,
      (∀ i j x, x ∈ A i → x ∈ A j → f i x = f j x) →
      ∃ g : Pt n →ᵃ[ℝ] ℝ, ∀ i x, x ∈ A i → g x = f i x) =
      (∀ f : ι → Pt n →ᵃ[ℝ] ℝ, compatible A f → glued A f) from rfl,
      universal_gluing_iff]
  exact ⟨fun h => h.le, fun h => le_antisymm h (overlaps_valid A)⟩

end
end SignalY.AffineGluing

#print axioms SignalY.AffineGluing.forget_mark
#print axioms SignalY.AffineGluing.mark_mem_carrier
#print axioms SignalY.AffineGluing.overlap_mem
#print axioms SignalY.AffineGluing.overlaps_valid
#print axioms SignalY.AffineGluing.homogenize_point
#print axioms SignalY.AffineGluing.affineReading_eval
#print axioms SignalY.AffineGluing.readFamily_mark
#print axioms SignalY.AffineGluing.compatibility_exact
#print axioms SignalY.AffineGluing.factor_from_kernel
#print axioms SignalY.AffineGluing.gluing_sufficient
#print axioms SignalY.AffineGluing.missing_relation_obstructs
#print axioms SignalY.AffineGluing.universal_gluing_iff
#print axioms SignalY.AffineGluing.original_gluing_criterion
