import PolygonFaceSelection

open Set MeasureTheory
open scoped ENNReal Pointwise
namespace ReflectedPolygonConstancy
open PolygonReflectedEvents (P point)
open PolygonEventArea (V vec vertices K area samples)
abbrev E := EuclideanSpace ℝ (Fin 2)

def anchor (x d : P) (t : ℝ) : V := vec x+t • vec d

def original {ι : Type*} (v : ι → P) : Set V := convexHull ℝ (range (vec ∘ v))

def base {ι : Type*} (v : ι → P) (x : P) (i : Bool × ι) : P :=
  if i.1 then (x.1-(v i.2).1,x.2-(v i.2).2)
  else ((v i.2).1-x.1,(v i.2).2-x.2)

def weight {ι : Type*} (i : Bool × ι) : ℝ := if i.1 then 1 else -1

def shifted (c : V) (S : Set V) : Set V := (fun z => z-c) '' S
def mirrored (c : V) (S : Set V) : Set V := (fun z => c-z) '' S
def rawHull (S : Set V) (c : V) : Set V :=
  convexHull ℝ (S ∪ (fun z => (2:ℝ) • c-z) '' S)

theorem fixed_vertex {ι : Type*} (v : ι → P) (x d : P) (i : ι) (t : ℝ) :
    vertices (base v x) d weight t (false,i) = vec (v i)-anchor x d t := by
  funext e; fin_cases e <;>
    simp [vertices,point,PolygonReflectedEvents.move,base,weight,vec,anchor] <;> ring

theorem reflected_vertex {ι : Type*} (v : ι → P) (x d : P) (i : ι) (t : ℝ) :
    vertices (base v x) d weight t (true,i) = anchor x d t-vec (v i) := by
  funext e; fin_cases e <;>
    simp [vertices,point,PolygonReflectedEvents.move,base,weight,vec,anchor] <;> ring

theorem vertex_range {ι : Type*} (v : ι → P) (x d : P) (t : ℝ) :
    range (vertices (base v x) d weight t) =
      shifted (anchor x d t) (range (vec ∘ v)) ∪ mirrored (anchor x d t) (range (vec ∘ v)) := by
  ext z
  constructor
  · rintro ⟨⟨b,i⟩,rfl⟩
    cases b
    · exact Or.inl ⟨vec (v i),mem_range_self i,(fixed_vertex v x d i t).symm⟩
    · exact Or.inr ⟨vec (v i),mem_range_self i,(reflected_vertex v x d i t).symm⟩
  · rintro (⟨y,⟨i,rfl⟩,rfl⟩|⟨y,⟨i,rfl⟩,rfl⟩)
    · exact ⟨(false,i),fixed_vertex v x d i t⟩
    · exact ⟨(true,i),reflected_vertex v x d i t⟩

theorem shift_vadd (c : V) (S : Set V) : shifted c S=(-c) +ᵥ S := by
  ext z
  rw [shifted,Set.mem_vadd_set]
  simp only [vadd_eq_add,mem_image]
  constructor <;> rintro ⟨y,hy,h⟩ <;> exact ⟨y,hy,by linear_combination h⟩

theorem shift_convex (c : V) (S : Set V) :
    shifted c (convexHull ℝ S)=convexHull ℝ (shifted c S) := by
  rw [shift_vadd,shift_vadd,convexHull_vadd]

theorem mirror_neg (c : V) (S : Set V) : mirrored c S=-(shifted c S) := by
  unfold mirrored
  rw [← image_neg_eq_neg,shifted,image_image]
  congr 1
  funext z
  abel

theorem mirror_convex (c : V) (S : Set V) :
    mirrored c (convexHull ℝ S)=convexHull ℝ (mirrored c S) := by
  rw [mirror_neg,mirror_neg,shift_convex,convexHull_neg]

theorem centered_hull {ι : Type*} (v : ι → P) (x d : P) (t : ℝ) :
    K (base v x) d weight t =
      convexHull ℝ (shifted (anchor x d t) (original v) ∪ mirrored (anchor x d t) (original v)) := by
  unfold K original
  rw [vertex_range,shift_convex,mirror_convex,
    convexHull_convexHull_union_left,convexHull_convexHull_union_right]

theorem shift_reflection (S : Set V) (c : V) :
    shifted c ((fun z => (2:ℝ) • c-z) '' S)=mirrored c S := by
  unfold shifted mirrored
  rw [image_image]
  congr 1
  funext z
  module

theorem raw_translation {ι : Type*} (v : ι → P) (x d : P) (t : ℝ) :
    K (base v x) d weight t =
      shifted (anchor x d t) (rawHull (original v) (anchor x d t)) := by
  rw [centered_hull]
  unfold rawHull
  rw [shift_convex]
  change _ = convexHull ℝ ((fun z => z-anchor x d t) '' (_ ∪ _))
  rw [image_union]
  change _ = convexHull ℝ (shifted (anchor x d t) (original v) ∪
    shifted (anchor x d t) ((fun z => (2:ℝ) • anchor x d t-z) '' original v))
  rw [shift_reflection]

theorem shift_interior (S : Set V) (c : V) (z : V) (hz : z ∈ interior S) :
    z-c ∈ interior (shifted c S) := by
  have he : shifted c S = (Homeomorph.addRight (-c)) '' S := by
    rfl
  rw [he,← (Homeomorph.addRight (-c)).image_interior]
  exact ⟨z,hz,rfl⟩

theorem mirror_interior (S : Set V) (c : V) (z : V) (hz : z ∈ interior S) :
    c-z ∈ interior (mirrored c S) := by
  let h : V ≃ₜ V := (Homeomorph.neg V).trans (Homeomorph.addRight c)
  have he : mirrored c S = h '' S := by
    unfold mirrored
    congr 1
    funext y
    change c-y = -y+c
    abel
  rw [he,← h.image_interior]
  exact ⟨z,hz,by change -z+c=c-z; abel⟩

/-- Although the observation anchor may lie on the original boundary,
it is a strict interior point in the full-dimensional reflected hull. -/
theorem center_interior {ι : Type*} (v : ι → P) (x d : P) (t : ℝ)
    (h : (interior (original v)).Nonempty) :
    0∈interior (K (base v x) d weight t) := by
  obtain ⟨z,hz⟩ := h
  rw [centered_hull]
  let A := shifted (anchor x d t) (original v)
  let B := mirrored (anchor x d t) (original v)
  have ha : z-anchor x d t ∈ interior (convexHull ℝ (A∪B)) :=
    interior_mono (subset_union_left.trans (subset_convexHull ℝ _))
      (shift_interior _ _ _ hz)
  have hb : anchor x d t-z ∈ interior (convexHull ℝ (A∪B)) :=
    interior_mono (subset_union_right.trans (subset_convexHull ℝ _))
      (mirror_interior _ _ _ hz)
  have hc := (convex_convexHull ℝ (A∪B)).interior ha hb
    (show (0:ℝ)≤1/2 by norm_num) (show (0:ℝ)≤1/2 by norm_num)
    (show (1/2:ℝ)+1/2=1 by norm_num)
  have he : (1/2:ℝ) • (z-anchor x d t)+(1/2:ℝ) • (anchor x d t-z)=0 := by module
  rwa [he] at hc

theorem shift_volume (c : V) (S : Set V) : volume (shifted c S)=volume S := by
  unfold shifted
  rw [show (fun z : V => z-c)=(fun z => z+(-c)) by funext z; simp [sub_eq_add_neg]]
  rw [image_add_right,measure_preimage_add_right]

theorem raw_area {ι : Type*} (v : ι → P) (x d : P) (t : ℝ) :
    area (base v x) d weight t = (volume (rawHull (original v) (anchor x d t))).toReal := by
  unfold area
  rw [raw_translation,shift_volume]

noncomputable def chart : E ≃L[ℝ] V := EuclideanSpace.equiv (Fin 2) ℝ

def originalE {ι : Type*} (v : ι → P) : Set E := chart ⁻¹' original v
noncomputable def anchorE (x d : P) (t : ℝ) : E := chart.symm (anchor x d t)

theorem originalE_image {ι : Type*} (v : ι → P) : chart '' originalE v = original v :=
  chart.surjective.image_preimage _

theorem raw_euclidean_image {ι : Type*} (v : ι → P) (x d : P) (t : ℝ) :
    chart '' convexHull ℝ (originalE v ∪ (fun z => (2:ℝ) • anchorE x d t-z) '' originalE v)
      = rawHull (original v) (anchor x d t) := by
  change chart.toLinearMap '' convexHull ℝ _ = _
  rw [chart.toLinearMap.image_convexHull]
  change convexHull ℝ (chart '' _) = _
  rw [image_union,originalE_image]
  unfold rawHull
  congr 2
  rw [← originalE_image v,image_image,image_image]
  congr 1

theorem actual_area {ι : Type*} (v : ι → P) (x d : P) (t : ℝ) :
    area (base v x) d weight t =
      (OMA.S_mo_286244.f (originalE v) (anchorE x d t)).toReal := by
  rw [raw_area,← raw_euclidean_image]
  let m : E ≃ᵐ V := (MeasurableEquiv.toLp 2 V).symm
  have h := OMA.P_mo_286244.vol_image_equiv m (PiLp.volume_preserving_ofLp (Fin 2))
    (convexHull ℝ (originalE v ∪ (fun z => (2:ℝ) • anchorE x d t-z) '' originalE v))
  change volume (chart '' convexHull ℝ (originalE v ∪
    (fun z => (2:ℝ) • anchorE x d t-z) '' originalE v)) =
    OMA.S_mo_286244.f (originalE v) (anchorE x d t) at h
  rw [h]

/-- The exact finite iff criterion on an arbitrary affine anchor
segment for the original Euclidean reflected-polygon reading. -/
theorem reflected_edge_constancy {ι : Type*} [Fintype ι] [Nonempty ι]
    (v : ι → P) (x d : P) (h : (interior (original v)).Nonempty) (C : ℝ) :
    (∀ t∈samples (PolygonReflectedEvents.events (base v x) d weight),
      0≤t → t≤1 → (OMA.S_mo_286244.f (originalE v) (anchorE x d t)).toReal=C) ↔
    (∀ t, 0≤t → t≤1 → (OMA.S_mo_286244.f (originalE v) (anchorE x d t)).toReal=C) := by
  simp only [← actual_area v x d]
  exact PolygonFaceSelection.automatic_event_constancy (base v x) d weight
    (fun t _ _ => center_interior v x d t h) C

/-- For the whole-boundary test the original polygon is first
translated to an interior origin. Keep every maximal labeled pair;
duplicate boundary tests are harmless. -/
noncomputable def originalPairs {ι : Type*} [Fintype ι] (v : ι → P) : Finset (ι × ι) :=
  PolygonFaceSelection.admittedPairs v (0,0) (fun _ => 0) 0

theorem static_vertices {ι : Type*} (v : ι → P) :
    vertices v (0,0) (fun _ => 0) 0 = vec ∘ v := by
  funext i
  simp [vertices,point,PolygonReflectedEvents.move]

theorem original_pair_max {ι : Type*} [Fintype ι] (v : ι → P) (e : ι × ι) :
    e∈originalPairs v ↔
      vec (v e.1) ≠ vec (v e.2) ∧
      (∀ k, 0 ≤ PolygonFrontierCertificate.side (vec (v e.1)) (vec (v e.2)) (vec (v k))) ∧
      (∀ k, PolygonFrontierCertificate.side (vec (v e.1)) (vec (v e.2)) (vec (v k))=0 →
        vec (v k) ∈ segment ℝ (vec (v e.1)) (vec (v e.2))) := by
  classical
  change e ∈ Finset.univ.filter (fun (i,j) => PolygonBoundaryRecovery.edge v (0,0) (fun _ => 0) i j 0) ↔ _
  rw [Finset.mem_filter]
  have he := PolygonEventArea.edge_to_maximal v (0,0) (fun _ => 0) e.1 e.2 0
  rw [static_vertices] at he
  exact ⟨fun h => he.mp h.2,fun h => ⟨Finset.mem_univ _,he.mpr h⟩⟩

theorem original_frontier {ι : Type*} [Fintype ι] [Nonempty ι]
    (v : ι → P) (h0 : 0∈interior (original v)) :
    frontier (original v) =
      ⋃ e : ↥(originalPairs v), segment ℝ (vec (v e.val.1)) (vec (v e.val.2)) := by
  classical
  let p := vec ∘ v
  let A := fun e : ↥(originalPairs v) => p e.val.1
  let B := fun e : ↥(originalPairs v) => p e.val.2
  have hm (e : ↥(originalPairs v)) := (original_pair_max v e.val).mp e.property
  have he : original v = PolygonFrontierCertificate.halfplanes A B := by
    apply Subset.antisymm
    · exact PolygonFrontierCertificate.original_hull_subset p A B (fun e k => (hm e).2.1 k)
    · change PolygonFrontierCertificate.halfplanes A B ⊆ convexHull ℝ (range p)
      rw [PolygonHullRecovery.exact_maximal_supporting p h0]
      intro z hz i j hij hside hmax
      let e : ↥(originalPairs v) := ⟨(i,j),(original_pair_max v (i,j)).mpr ⟨hij,hside,hmax⟩⟩
      exact hz e
  have hface : PolygonFrontierCertificate.exactFaces A B := by
    intro e
    refine ⟨(hm e).1,?_⟩
    rw [← he]
    exact PolygonHullRecovery.original_face p e.val.1 e.val.2 (hm e).2.1 (hm e).2.2
  rw [he,PolygonFrontierCertificate.frontier_eq_faces A B hface]
  rfl

def delta (a b : P) : P := (b.1-a.1,b.2-a.2)

theorem vec_delta (a b : P) : vec (delta a b)=vec b-vec a := by
  funext i; fin_cases i <;> rfl

theorem anchor_segment (a b : P) (t : ℝ) (ht0 : 0≤t) (ht1 : t≤1) :
    anchor a (delta a b) t ∈ segment ℝ (vec a) (vec b) := by
  refine ⟨1-t,t,sub_nonneg.mpr ht1,ht0,by ring,?_⟩
  rw [anchor,vec_delta]
  module

theorem segment_anchor (a b : P) (z : V) (hz : z∈segment ℝ (vec a) (vec b)) :
    ∃ t : ℝ, 0≤t ∧ t≤1 ∧ z=anchor a (delta a b) t := by
  obtain ⟨u,v,hu,hv,huv,rfl⟩ := hz
  refine ⟨v,hv,by linarith,?_⟩
  rw [anchor,vec_delta,show u=1-v by linarith]
  module

theorem originalE_frontier {ι : Type*} (v : ι → P) (z : E) :
    z∈frontier (originalE v) ↔ chart z∈frontier (original v) := by
  change z∈frontier (chart ⁻¹' original v) ↔ z∈chart ⁻¹' frontier (original v)
  exact Iff.of_eq (congrArg (fun S : Set E => z ∈ S)
    (chart.toHomeomorph.preimage_frontier (original v)).symm)

/-- Finite test for every actual boundary point, not merely selected
vertices. This is stated with an interior origin, which is available
after translating a full-dimensional polygon. -/
theorem whole_boundary_constancy {ι : Type*} [Fintype ι] [Nonempty ι]
    (v : ι → P) (h0 : 0∈interior (original v)) (C : ℝ) :
    (∀ e : ↥(originalPairs v), ∀ t∈samples
      (PolygonReflectedEvents.events (base v (v e.val.1)) (delta (v e.val.1) (v e.val.2)) weight),
      0≤t → t≤1 →
      (OMA.S_mo_286244.f (originalE v) (anchorE (v e.val.1) (delta (v e.val.1) (v e.val.2)) t)).toReal=C) ↔
    (∀ z∈frontier (originalE v), (OMA.S_mo_286244.f (originalE v) z).toReal=C) := by
  constructor
  · intro h z hz
    have hf := (originalE_frontier v z).mp hz
    rw [original_frontier v h0] at hf
    obtain ⟨e,he⟩ := mem_iUnion.mp hf
    obtain ⟨t,ht0,ht1,ht⟩ := segment_anchor _ _ _ he
    have hzz : z=anchorE (v e.val.1) (delta (v e.val.1) (v e.val.2)) t := by
      apply chart.injective
      rw [ht,anchorE,chart.apply_symm_apply]
    rw [hzz]
    exact (reflected_edge_constancy v _ _ ⟨0,h0⟩ C).mp (h e) t ht0 ht1
  · intro h e t _ ht0 ht1
    apply h
    apply (originalE_frontier v _).mpr
    rw [anchorE,chart.apply_symm_apply,original_frontier v h0]
    exact mem_iUnion.mpr ⟨e,anchor_segment _ _ t ht0 ht1⟩

#print axioms static_vertices
#print axioms original_pair_max
#print axioms original_frontier
#print axioms vec_delta
#print axioms anchor_segment
#print axioms segment_anchor
#print axioms originalE_frontier
#print axioms whole_boundary_constancy
#print axioms fixed_vertex
#print axioms reflected_vertex
#print axioms vertex_range
#print axioms shift_vadd
#print axioms shift_convex
#print axioms mirror_neg
#print axioms mirror_convex
#print axioms centered_hull
#print axioms shift_reflection
#print axioms raw_translation
#print axioms shift_interior
#print axioms mirror_interior
#print axioms center_interior
#print axioms shift_volume
#print axioms raw_area
#print axioms originalE_image
#print axioms raw_euclidean_image
#print axioms actual_area
#print axioms reflected_edge_constancy
end ReflectedPolygonConstancy
