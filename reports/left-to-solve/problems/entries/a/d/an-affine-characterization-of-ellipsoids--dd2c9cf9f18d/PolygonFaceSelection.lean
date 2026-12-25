import PolygonEventArea

open Set
open scoped BigOperators
namespace PolygonFaceSelection
open PolygonReflectedEvents
open PolygonEventArea
open PolygonBoundaryRecovery (between edge convex_combination_between)
open PolygonHullRecovery (lin parameter parameter_recover parameter_left parameter_right segment_side_zero)
open PolygonFrontierCertificate (side)
abbrev V := Fin 2 → ℝ

/-- The scalar coordinate on a supporting line preserves convex
combinations, including endpoints. -/
theorem parameter_combo (A B X Y : V) (u v : ℝ) (h : u+v=1) :
    parameter A B (u • X+v • Y) =
      u*parameter A B X+v*parameter A B Y := by
  unfold parameter
  rw [← mul_div_assoc,← mul_div_assoc,← add_div]
  congr 1
  simp [lin]
  linear_combination ((B 0-A 0)*A 0+(B 1-A 1)*A 1)*h

theorem parameter_between (A B X Y z : V) (hz : z∈segment ℝ X Y) :
    between (parameter A B X) (parameter A B Y) (parameter A B z) := by
  obtain ⟨u,v,hu,hv,huv,rfl⟩ := hz
  rw [parameter_combo _ _ _ _ _ _ huv]
  exact convex_combination_between _ _ _ _ hu hv huv

theorem interval_endpoints (c d : ℝ)
    (hc : between 0 1 c) (hd : between 0 1 d)
    (h0 : between c d 0) (h1 : between c d 1) :
    (c=0 ∧ d=1) ∨ (c=1 ∧ d=0) := by
  rcases hc with hc|hc <;> rcases hd with hd|hd <;>
    rcases h0 with h0|h0 <;> rcases h1 with h1|h1 <;>
    first
    | (left; constructor <;> linarith [hc.1,hc.2,hd.1,hd.2,h0.1,h0.2,h1.1,h1.2])
    | (right; constructor <;> linarith [hc.1,hc.2,hd.1,hd.2,h0.1,h0.2,h1.1,h1.2])


/-- The exact geometric segment determines its two endpoints up to
the order, not up to arbitrary labels or sampling. -/
theorem segment_endpoints (A B C D : V) (hne : A≠B)
    (h : segment ℝ A B=segment ℝ C D) :
    (C=A ∧ D=B) ∨ (C=B ∧ D=A) := by
  have hc : C∈segment ℝ A B := by rw [h]; exact left_mem_segment ℝ C D
  have hd : D∈segment ℝ A B := by rw [h]; exact right_mem_segment ℝ C D
  have ha : A∈segment ℝ C D := by rw [← h]; exact left_mem_segment ℝ A B
  have hb : B∈segment ℝ C D := by rw [← h]; exact right_mem_segment ℝ A B
  have hC := parameter_between A B A B C hc
  have hD := parameter_between A B A B D hd
  have hA := parameter_between A B C D A ha
  have hB := parameter_between A B C D B hb
  rw [parameter_left,parameter_right A B hne] at hC hD
  rw [parameter_left] at hA
  rw [parameter_right A B hne] at hB
  have heC := parameter_recover A B C hne (segment_side_zero A B C hc)
  have heD := parameter_recover A B D hne (segment_side_zero A B D hd)
  rcases interval_endpoints _ _ hC hD hA hB with h0|h0
  · left
    refine ⟨?_,?_⟩
    · rw [heC,h0.1,zero_smul,add_zero]
    · rw [heD,h0.2,one_smul]; abel
  · right
    refine ⟨?_,?_⟩
    · rw [heC,h0.1,one_smul]; abel
    · rw [heD,h0.2,zero_smul,add_zero]

section Moving
variable {ι : Type*} [Fintype ι] [Nonempty ι]
variable (a : ι → P) (d : P) (w : ι → ℝ) (t : ℝ)

omit [Fintype ι] [Nonempty ι] in
/-- If two maximal directed faces have all four cross-readings zero,
they share the complete segment. Full dimension rules out opposite
orientation. Their actual ordered endpoint pair is consequently equal. -/
theorem cross_zero_same (h0 : 0∈interior (K a d w t)) (i j k l : ι)
    (hij : edge a d w i j t) (hkl : edge a d w k l t)
    (h1 : orient (point a d w i t) (point a d w j t) (point a d w k t)=0)
    (h2 : orient (point a d w i t) (point a d w j t) (point a d w l t)=0)
    (h3 : orient (point a d w k t) (point a d w l t) (point a d w i t)=0)
    (h4 : orient (point a d w k t) (point a d w l t) (point a d w j t)=0) :
    point a d w i t=point a d w k t ∧ point a d w j t=point a d w l t := by
  let p := vertices a d w t
  have hi := (edge_to_maximal a d w i j t).mp hij
  have hk := (edge_to_maximal a d w k l t).mp hkl
  have he : segment ℝ (p i) (p j)=segment ℝ (p k) (p l) := by
    apply Subset.antisymm
    · exact (convex_segment (𝕜 := ℝ) (p k) (p l)).segment_subset (hk.2.2 i h3) (hk.2.2 j h4)
    · exact (convex_segment (𝕜 := ℝ) (p i) (p j)).segment_subset (hi.2.2 k h1) (hi.2.2 l h2)
  rcases segment_endpoints (p i) (p j) (p k) (p l) hi.1 he with h | h
  · exact ⟨vec_injective h.1.symm,vec_injective h.2.symm⟩
  · exfalso
    obtain ⟨m,hm⟩ := PolygonHullRecovery.exists_off_line p (p i) (p j) hi.1 h0
    have hpos := hi.2.1 m
    have hneg := hk.2.1 m
    change 0 ≤ side (p k) (p l) (p m) at hneg
    rw [h.1,h.2,PolygonHullRecovery.side_reverse] at hneg
    exact hm (by linarith)

/-- A finite full-dimensional hull has a maximal supporting pair.
The bounded original hull supplies an exterior point, and the
previous separation and maximal extension supply the actual labels. -/
theorem exists_edge (h0 : 0∈interior (K a d w t)) : ∃ i j, edge a d w i j t := by
  let p := vertices a d w t
  have hcompact : IsCompact (K a d w t) := (finite_range p).isCompact_convexHull ℝ
  obtain ⟨C,hC⟩ := hcompact.isBounded.exists_norm_le
  let x : V := ![max C 0+1,0]
  have hx : x∉K a d w t := by
    intro hxm
    have hh := (norm_le_pi_norm x 0).trans (hC _ hxm)
    change ‖max C 0+1‖≤C at hh
    rw [Real.norm_eq_abs,abs_of_nonneg (by linarith [le_max_right C 0])] at hh
    linarith [le_max_left C 0]
  obtain ⟨i,j,hne,_,hs⟩ := PolygonHullRecovery.exterior_side p h0 x hx
  obtain ⟨k,l,hkl,hs',hm,_,_,_⟩ := PolygonHullRecovery.maximal_pair p i j hne hs
  exact ⟨k,l,(edge_to_maximal a d w k l t).mpr ⟨hkl,hs',hm⟩⟩

/-- Enumerate finite labeled pairs, filter exact maximal edges, then
deduplicate by the actual ordered geometric pair. -/
noncomputable def admittedPairs : Finset (ι × ι) := by
  classical
  exact Finset.univ.filter (fun (i,j) => edge a d w i j t)

def endpoints (e : ι × ι) : P × P :=
  (point a d w e.1 t,point a d w e.2 t)

noncomputable def geometricPairs : Finset (P × P) := by
  classical
  exact (admittedPairs a d w t).image (endpoints a d w t)

omit [Nonempty ι] in
theorem geometricPairs_bound :
    (geometricPairs a d w t).card ≤ (Fintype.card ι)^2 := by
  classical
  unfold geometricPairs
  calc
    ((admittedPairs a d w t).image (endpoints a d w t)).card ≤
        (admittedPairs a d w t).card := Finset.card_image_le
    _ ≤ (Finset.univ : Finset (ι × ι)).card := Finset.card_filter_le _ _
    _ = _ := by simp [Fintype.card_prod,pow_two]

theorem geometricPairs_nonempty (h0 : 0∈interior (K a d w t)) :
    (geometricPairs a d w t).Nonempty := by
  classical
  obtain ⟨i,j,hij⟩ := exists_edge a d w t h0
  exact ⟨endpoints a d w t (i,j),Finset.mem_image.mpr
    ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij⟩,rfl⟩⟩

noncomputable def representative (e : ↥(geometricPairs a d w t)) : ι × ι := by
  classical
  exact Classical.choose (Finset.mem_image.mp e.property)

omit [Nonempty ι] in
theorem representative_spec (e : ↥(geometricPairs a d w t)) :
    edge a d w (representative a d w t e).1 (representative a d w t e).2 t ∧
    endpoints a d w t (representative a d w t e)=e.val := by
  classical
  have hh := Classical.choose_spec (Finset.mem_image.mp e.property)
  exact ⟨(Finset.mem_filter.mp hh.1).2,hh.2⟩

omit [Nonempty ι] in
/-- The representative list is complete, duplicate-free and satisfies
all three parts of the area certificate. -/
theorem representative_cert (h0 : 0∈interior (K a d w t)) :
    cert a d w (fun e : ↥(geometricPairs a d w t) => (representative a d w t e).1)
      (fun e : ↥(geometricPairs a d w t) => (representative a d w t e).2) t := by
  classical
  refine ⟨fun e => (representative_spec a d w t e).1,?_,?_⟩
  · intro i j hij
    have hm : endpoints a d w t (i,j)∈geometricPairs a d w t :=
      Finset.mem_image.mpr ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij⟩,rfl⟩
    let e : ↥(geometricPairs a d w t) := ⟨_,hm⟩
    have he := (representative_spec a d w t e).2
    exact ⟨e,congrArg Prod.fst he,congrArg Prod.snd he⟩
  · intro e f hne
    by_contra! hn
    obtain ⟨he1,he2⟩ := cross_zero_same a d w t h0 _ _ _ _
      (representative_spec a d w t e).1 (representative_spec a d w t f).1
      hn.1 hn.2.1 hn.2.2.1 hn.2.2.2
    apply hne
    apply Subtype.ext
    rw [← (representative_spec a d w t e).2,← (representative_spec a d w t f).2]
    exact Prod.ext he1 he2

theorem exists_certificate (h0 : 0∈interior (K a d w t)) :
    ∃ n : ℕ, 0<n ∧ ∃ L R : Fin n → ι, cert a d w L R t := by
  classical
  let S := ↥(geometricPairs a d w t)
  let : Nonempty S := by
    obtain ⟨x,hx⟩ := geometricPairs_nonempty a d w t h0
    exact ⟨⟨x,hx⟩⟩
  let n := Fintype.card S
  let en := (Fintype.equivFin S).symm
  let L := fun i : Fin n => (representative a d w t (en i)).1
  let R := fun i : Fin n => (representative a d w t (en i)).2
  have hc := representative_cert a d w t h0
  refine ⟨n,Fintype.card_pos,L,R,?_,?_,?_⟩
  · intro e
    exact hc.1 (en e)
  · intro i j hij
    obtain ⟨e,hL,hR⟩ := hc.2.1 i j hij
    obtain ⟨k,rfl⟩ := en.surjective e
    exact ⟨k,hL,hR⟩
  · intro e f hne
    exact hc.2.2 (en e) (en f) (fun h => hne (en.injective h))

/-- Exact finite boundary constancy for arbitrary parallel trajectories,
with no supplied face-list hypothesis. The geometric condition is the
actual interior center throughout the interval. -/
theorem automatic_event_constancy
    (h0 : ∀ t, 0≤t → t≤1 → 0∈interior (K a d w t)) (C : ℝ) :
    (∀ t∈samples (events a d w), 0≤t → t≤1 → area a d w t=C) ↔
      (∀ t, 0≤t → t≤1 → area a d w t=C) := by
  apply event_constancy a d w h0 ?_ C
  intro l r hl hlr hr _
  exact exists_certificate a d w ((l+r)/2) (h0 _ (by linarith) (by linarith))
end Moving

#print axioms parameter_combo
#print axioms parameter_between
#print axioms interval_endpoints
#print axioms segment_endpoints
#print axioms cross_zero_same
#print axioms exists_edge
#print axioms geometricPairs_bound
#print axioms geometricPairs_nonempty
#print axioms representative_spec
#print axioms representative_cert
#print axioms exists_certificate
#print axioms automatic_event_constancy
end PolygonFaceSelection
