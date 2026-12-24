import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

namespace SignalY.SubpolytopeExposedCount
open Set
open scoped Classical
noncomputable section

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

def hull (B : Finset E) : Set E := convexHull ℝ (B : Set E)
def close (S B : Finset E) : Finset E := S.filter fun x => x ∈ hull B
def admitted (S B : Finset E) : Prop :=
  B ⊆ S ∧ (∀ x ∈ S, x ∈ hull B → x ∈ B) ∧
    affineSpan ℝ (B : Set E) = affineSpan ℝ (S : Set E)

theorem mem_close_iff (S B : Finset E) (x : E) :
    x ∈ close S B ↔ x ∈ S ∧ x ∈ hull B := by
  simp [close]

theorem hull_mono {A B : Finset E} (h : A ⊆ B) :
    hull A ⊆ hull B :=
  convexHull_mono (Finset.coe_subset.mpr h)

theorem included_close {S B : Finset E} (h : B ⊆ S) : B ⊆ close S B := by
  intro x hx
  exact (mem_close_iff S B x).mpr ⟨h hx, subset_convexHull ℝ _ hx⟩

/-- Closing only relative to the original finite carrier preserves the hull exactly. -/
theorem hull_close {S B : Finset E} (h : B ⊆ S) :
    hull (close S B) = hull B := by
  apply Subset.antisymm
  · apply convexHull_min _ (convex_convexHull ℝ _)
    exact fun x hx => ((mem_close_iff S B x).mp hx).2
  · exact hull_mono (included_close h)

theorem close_idempotent {S B : Finset E} (h : B ⊆ S) :
    close S (close S B) = close S B := by
  ext x
  rw [mem_close_iff, hull_close h, mem_close_iff]

/-- A strict exposed maximum cannot be recovered from other input sites. -/
theorem exposed_not_in_erased_hull {S : Finset E} {x : E}
    (f : E →ₗ[ℝ] ℝ) (hf : ∀ y ∈ S.erase x, f y < f x) :
    x ∉ hull (S.erase x) := by
  have hs : hull (S.erase x) ⊆ {y : E | f y < f x} :=
    convexHull_min (fun y hy => hf y hy)
      (convex_halfSpace_lt f.isLinear (f x))
  intro hx
  exact (lt_irrefl (f x)) (hs hx)

/-- Selected optional vertices survive closure; unselected ones cannot be created. -/
theorem recover_vertex {S A B C : Finset E} (hA : A ⊆ S) (hB : B ⊆ S)
    (hdis : Disjoint A B) (hC : C ⊆ B)
    (hex : ∀ x ∈ B, x ∉ hull (S.erase x))
    {x : E} (hx : x ∈ B) :
    x ∈ close S (A ∪ C) ↔ x ∈ C := by
  constructor
  · intro h
    by_contra hxc
    have hxA : x ∉ A := fun ha => Finset.disjoint_left.mp hdis ha hx
    have hdel : A ∪ C ⊆ S.erase x := by
      intro y hy
      rcases Finset.mem_union.mp hy with ha | hc
      · exact Finset.mem_erase.mpr ⟨fun hyx => hxA (hyx ▸ ha),hA ha⟩
      · exact Finset.mem_erase.mpr ⟨fun hyx => hxc (hyx ▸ hc),hB (hC hc)⟩
    exact hex x hx (hull_mono hdel ((mem_close_iff S (A ∪ C) x).mp h).2)
  · intro h
    exact (mem_close_iff S (A ∪ C) x).mpr
      ⟨hB (hC h), subset_convexHull ℝ _ (Finset.mem_union_right A h)⟩

/-- The optional-site subset is an exact witness, not an arbitrary vertex list. -/
theorem recover_selection {S A B C : Finset E} (hA : A ⊆ S) (hB : B ⊆ S)
    (hdis : Disjoint A B) (hC : C ⊆ B)
    (hex : ∀ x ∈ B, x ∉ hull (S.erase x)) :
    close S (A ∪ C) ∩ B = C := by
  ext x
  simp only [Finset.mem_inter]
  constructor
  · rintro ⟨hx,hxb⟩
    exact (recover_vertex hA hB hdis hC hex hxb).mp hx
  · intro hx
    exact ⟨(recover_vertex hA hB hdis hC hex (hC hx)).mpr hx,hC hx⟩

/-- The exact selection order is recovered even when the closed sets contain extra sites. -/
theorem selection_order_iff {S A B C D : Finset E} (hA : A ⊆ S) (hB : B ⊆ S)
    (hdis : Disjoint A B) (hC : C ⊆ B) (hD : D ⊆ B)
    (hex : ∀ x ∈ B, x ∉ hull (S.erase x)) :
    close S (A ∪ C) ⊆ close S (A ∪ D) ↔ C ⊆ D := by
  constructor
  · intro h x hx
    have hxb := hC hx
    exact (recover_vertex hA hB hdis hD hex hxb).mp
      (h ((recover_vertex hA hB hdis hC hex hxb).mpr hx))
  · intro h x hx
    obtain ⟨hxS,hxh⟩ := (mem_close_iff S (A ∪ C) x).mp hx
    have hU : A ∪ C ⊆ A ∪ D := Finset.union_subset_union (fun _ h => h) h
    exact (mem_close_iff S (A ∪ D) x).mpr ⟨hxS,hull_mono hU hxh⟩

/-- Once the fixed base spans the carrier, no optional selection loses dimension. -/
theorem close_admitted {S A C : Finset E}
    (hA : A ⊆ S) (hC : C ⊆ S)
    (hspan : affineSpan ℝ (A : Set E) = affineSpan ℝ (S : Set E)) :
    admitted S (close S (A ∪ C)) := by
  have hU : A ∪ C ⊆ S := Finset.union_subset hA hC
  have hcl : close S (A ∪ C) ⊆ S := Finset.filter_subset _ _
  refine ⟨hcl, ?_, ?_⟩
  · intro x hx hh
    rw [hull_close hU] at hh
    exact (mem_close_iff S (A ∪ C) x).mpr ⟨hx,hh⟩
  · apply le_antisymm (affineSpan_mono ℝ (Finset.coe_subset.mpr hcl))
    rw [← hspan]
    apply affineSpan_mono ℝ
    exact Finset.coe_subset.mpr (Finset.subset_union_left.trans (included_close hU))

/-- The entire Boolean choice space embeds into admitted full-span closed sets. -/
theorem exposed_count_lower {S A B : Finset E}
    (hA : A ⊆ S) (hB : B ⊆ S) (hdis : Disjoint A B)
    (hspan : affineSpan ℝ (A : Set E) = affineSpan ℝ (S : Set E))
    (hex : ∀ x ∈ B, x ∉ hull (S.erase x)) :
    2 ^ B.card ≤ (S.powerset.filter (admitted S)).card := by
  let f := fun C : Finset E => close S (A ∪ C)
  have hi : Set.InjOn f (B.powerset : Set (Finset E)) := by
    intro C hC D hD he
    change close S (A ∪ C) = close S (A ∪ D) at he
    have hc := recover_selection hA hB hdis (Finset.mem_powerset.mp hC) hex
    have hd := recover_selection hA hB hdis (Finset.mem_powerset.mp hD) hex
    rw [he, hd] at hc
    exact hc.symm
  have hm : B.powerset.image f ⊆ S.powerset.filter (admitted S) := by
    intro C hC
    obtain ⟨D,hD,rfl⟩ := Finset.mem_image.mp hC
    have hg := close_admitted hA ((Finset.mem_powerset.mp hD).trans hB) hspan
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hg.1,hg⟩
  calc
    2 ^ B.card = B.powerset.card := (Finset.card_powerset _).symm
    _ = (B.powerset.image f).card := (Finset.card_image_of_injOn hi).symm
    _ ≤ _ := Finset.card_le_card hm

/-- Count directly from the strict exposure witnesses if these are supplied. -/
theorem exposed_count_from_functionals {S A B : Finset E}
    (hA : A ⊆ S) (hB : B ⊆ S) (hdis : Disjoint A B)
    (hspan : affineSpan ℝ (A : Set E) = affineSpan ℝ (S : Set E))
    (hex : ∀ x ∈ B, ∃ f : E →ₗ[ℝ] ℝ, ∀ y ∈ S.erase x, f y < f x) :
    2 ^ B.card ≤ (S.powerset.filter (admitted S)).card :=
  exposed_count_lower hA hB hdis hspan (fun x hx => by
    obtain ⟨f,hf⟩ := hex x hx
    exact exposed_not_in_erased_hull f hf)

/-- Remove the vertices already used by the fixed spanning base. -/
theorem exposed_count_remaining {S A V : Finset E}
    (hA : A ⊆ S) (hV : V ⊆ S)
    (hspan : affineSpan ℝ (A : Set E) = affineSpan ℝ (S : Set E))
    (hex : ∀ x ∈ V, x ∉ hull (S.erase x)) :
    2 ^ (V.card - (A ∩ V).card) ≤ (S.powerset.filter (admitted S)).card := by
  have hb : V \ A ⊆ S := (Finset.sdiff_subset : V \ A ⊆ V).trans hV
  have hd : Disjoint A (V \ A) := by
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    exact (Finset.mem_sdiff.mp hx').2 hx
  have hh := exposed_count_lower hA hb hd hspan
    (fun x hx => hex x (Finset.mem_sdiff.mp hx).1)
  rwa [Finset.card_sdiff] at hh

/-- For a spanning anchor with at most d+1 sites: at least 2^(v-d-1). -/
theorem exposed_count_dimension_bound {S A V : Finset E} (d : ℕ)
    (hA : A ⊆ S) (hV : V ⊆ S)
    (hcard : A.card ≤ d+1)
    (hspan : affineSpan ℝ (A : Set E) = affineSpan ℝ (S : Set E))
    (hex : ∀ x ∈ V, x ∉ hull (S.erase x)) :
    2 ^ (V.card - (d+1)) ≤ (S.powerset.filter (admitted S)).card := by
  have hk : (A ∩ V).card ≤ d+1 :=
    (Finset.card_le_card Finset.inter_subset_left).trans hcard
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le_sub_left hk V.card)).trans
    (exposed_count_remaining hA hV hspan hex)

/-- Select the anchor directly from the original finite carrier. -/
theorem spanning_anchor [FiniteDimensional ℝ E] (S : Finset E) :
    ∃ A : Finset E, A ⊆ S ∧ A.card ≤ Module.finrank ℝ E + 1 ∧
      affineSpan ℝ (A : Set E) = affineSpan ℝ (S : Set E) := by
  obtain ⟨T,hTS,hspan,hind⟩ := exists_affineIndependent ℝ E (S : Set E)
  have hfinite : T.Finite := S.finite_toSet.subset hTS
  let _ := hfinite.fintype
  refine ⟨hfinite.toFinset,?_,?_,?_⟩
  · intro x hx
    exact hTS (hfinite.mem_toFinset.mp hx)
  · rw [hfinite.card_toFinset]
    exact hind.card_le_finrank_succ.trans
      (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  · rw [hfinite.coe_toFinset]
    exact hspan

/-- In ambient dimension d, all exposed sites beyond a spanning anchor of
at most d+1 sites provide independent choices. -/
theorem lower_by_dimension [FiniteDimensional ℝ E] {S V : Finset E}
    (hV : V ⊆ S) (hex : ∀ x ∈ V, x ∉ hull (S.erase x)) :
    2 ^ (V.card - (Module.finrank ℝ E + 1)) ≤
      (S.powerset.filter (admitted S)).card := by
  obtain ⟨A,hA,hcard,hspan⟩ := spanning_anchor S
  exact exposed_count_dimension_bound (Module.finrank ℝ E) hA hV hcard hspan hex

/-- The vertices are the original sites that are extreme in the actual hull. -/
def vertexSites (S : Finset E) : Finset E :=
  S.filter fun x => x ∈ (hull S).extremePoints ℝ

theorem vertex_sites_exact (S : Finset E) :
    (vertexSites S : Set E) = (hull S).extremePoints ℝ := by
  ext x
  simp only [Finset.mem_coe, vertexSites, Finset.mem_filter]
  constructor
  · exact And.right
  · intro hx
    exact ⟨extremePoints_convexHull_subset hx,hx⟩

theorem vertex_not_erased {S : Finset E} {x : E}
    (hx : x ∈ vertexSites S) : x ∉ hull (S.erase x) := by
  have he : x ∈ (hull S).extremePoints ℝ := by
    rw [← vertex_sites_exact]
    exact hx
  have hnot := ((convex_convexHull ℝ (S : Set E)).mem_extremePoints_iff_mem_sdiff_convexHull_sdiff.mp he).2
  intro hxH
  apply hnot
  apply convexHull_mono _ hxH
  intro y hy
  have h := Finset.mem_erase.mp hy
  exact ⟨subset_convexHull ℝ _ h.2,fun he => h.1 he⟩

/-- The count bound uses the actual number of vertices of the input hull,
not the number of arbitrary generators or an experimentally selected family. -/
theorem count_actual_vertices [FiniteDimensional ℝ E] (S : Finset E) :
    2 ^ ((vertexSites S).card - (Module.finrank ℝ E + 1)) ≤
      (S.powerset.filter (admitted S)).card :=
  lower_by_dimension (Finset.filter_subset _ _) (fun _ h => vertex_not_erased h)

end
end SignalY.SubpolytopeExposedCount

#print axioms SignalY.SubpolytopeExposedCount.mem_close_iff
#print axioms SignalY.SubpolytopeExposedCount.hull_mono
#print axioms SignalY.SubpolytopeExposedCount.included_close
#print axioms SignalY.SubpolytopeExposedCount.hull_close
#print axioms SignalY.SubpolytopeExposedCount.close_idempotent
#print axioms SignalY.SubpolytopeExposedCount.exposed_not_in_erased_hull
#print axioms SignalY.SubpolytopeExposedCount.recover_vertex
#print axioms SignalY.SubpolytopeExposedCount.recover_selection
#print axioms SignalY.SubpolytopeExposedCount.close_admitted
#print axioms SignalY.SubpolytopeExposedCount.exposed_count_lower
#print axioms SignalY.SubpolytopeExposedCount.exposed_count_from_functionals

#print axioms SignalY.SubpolytopeExposedCount.selection_order_iff
#print axioms SignalY.SubpolytopeExposedCount.exposed_count_remaining
#print axioms SignalY.SubpolytopeExposedCount.exposed_count_dimension_bound

#print axioms SignalY.SubpolytopeExposedCount.spanning_anchor
#print axioms SignalY.SubpolytopeExposedCount.lower_by_dimension

#print axioms SignalY.SubpolytopeExposedCount.vertex_sites_exact
#print axioms SignalY.SubpolytopeExposedCount.vertex_not_erased
#print axioms SignalY.SubpolytopeExposedCount.count_actual_vertices
