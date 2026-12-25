import PolygonBalancedDirections

open Set MeasureTheory
open scoped ENNReal
namespace HeptagonOddDirections
open ReflectedAreaConvexity QuadrilateralEdgeStrip PentagonPairRestriction HexagonOppositePairs
open PolygonBalancedDirections HexagonShortExclusion

/-- A strict cyclic polygon has a positive signed triangle determinant
at every vertex off an oriented original edge. -/
def strictSides (v : Fin 7 → P) : Prop :=
  ∀ i j : Fin 7, j≠i → j≠i+1 → 0<tri (v i) (v (i+1)) (v j)

def edgeVector (v : Fin 7 → P) (i : Fin 7) : P := v (i+1)-v i

def normal (v : Fin 7 → P) (i : Fin 7) : P →ₗ[ℝ] ℝ where
  toFun z := det2 (edgeVector v i) z
  map_add' a b := by unfold det2; simp; ring
  map_smul' a b := by unfold det2; simp [smul_eq_mul]; ring

theorem normal_diff (v : Fin 7 → P) (i j : Fin 7) :
    normal v i (v j)-normal v i (v i)=tri (v i) (v (i+1)) (v j) := by
  change det2 (v (i+1)-v i) (v j)-det2 (v (i+1)-v i) (v i)=_
  unfold tri det2; simp; ring

theorem normal_edge_eq (v : Fin 7 → P) (i : Fin 7) :
    normal v i (v (i+1))=normal v i (v i) := by
  have h := normal_diff v i (i+1)
  have he : tri (v i) (v (i+1)) (v (i+1))=0 := by unfold tri det2; ring
  rw [he] at h; linarith

theorem strict_edge_chart (v : Fin 7 → P) (C : Set P)
    (hC : C=convexHull ℝ (Set.range v)) (hstrict : strictSides v)
    (hedge : ∀ i, edgeSide C (v i) (v (i+1))) (i : Fin 7) :
    ∃ f : P ≃ᵃ[ℝ] P, FullEdgeChart C (v i) (v (i+1)) f := by
  obtain ⟨f,hfa,hfb,hside⟩ := edge_chart C _ _ (hedge i)
  have hmem (j : Fin 7) : v j∈C := hC.symm ▸ subset_convexHull ℝ _ ⟨j,rfl⟩
  have hj : i+2≠i := by exact (fun h => (show (2:Fin 7)≠0 by decide) (add_left_cancel (h.trans (add_zero i).symm)))
  have hj' : i+2≠i+1 := fun h => (show (2:Fin 7)≠1 by decide) (add_left_cancel h)
  have hsign : triFactor f<0 := by
    have hh := tri_affine f (v i) (v (i+1)) (v (i+2))
    rw [hfa,hfb] at hh
    have hz : -(f (v (i+2))).1=triFactor f*tri (v i) (v (i+1)) (v (i+2)) := by
      simpa [tri,det2] using hh
    have hn : triFactor f*tri (v i) (v (i+1)) (v (i+2))≤0 := by
      rw [← hz]; linarith [hside (v (i+2)) (hmem (i+2))]
    exact lt_of_le_of_ne (nonpos_of_mul_nonpos_left hn (hstrict i (i+2) hj hj')) (triFactor_ne_zero f)
  have hheight (j : Fin 7) (hn : j≠i) (hn' : j≠i+1) : 0<(f (v j)).1 := by
    have hh := tri_affine f (v i) (v (i+1)) (v j)
    rw [hfa,hfb] at hh
    have hz : -(f (v j)).1=triFactor f*tri (v i) (v (i+1)) (v j) := by simpa [tri,det2] using hh
    linarith [mul_neg_of_neg_of_pos hsign (hstrict i j hn hn')]
  refine ⟨f,hfa,hfb,(hedge i).1,(hedge i).2.1,?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩; exact hside z hz
  · have he : f '' C=convexHull ℝ (Set.range (fun j => f (v j))) := by
      change f.toAffineMap '' C=_
      rw [hC,AffineMap.image_convexHull]
      exact congrArg (convexHull ℝ) (range_comp' f v).symm
    rw [he]
    apply zero_face_generators
    rintro _ ⟨j,rfl⟩
    refine ⟨hside _ (hmem j),?_⟩
    intro hzero
    change 0≤(f (v j)).2 ∧ (f (v j)).2≤1
    by_cases h₀ : j=i
    · rw [h₀,hfa]; norm_num
    by_cases h₁ : j=i+1
    · rw [h₁,hfb]; norm_num
    exact (ne_of_gt (hheight j h₀ h₁) hzero).elim

/-- A midline between the two extreme support readings of the edge
normal. The minimum is attained by both original edge endpoints. -/
noncomputable def topSite (v : Fin 7 → P) (i : Fin 7) : Fin 7 :=
  Classical.choose (Finset.exists_max_image (Finset.univ : Finset (Fin 7))
    (fun j => normal v i (v j)) Finset.univ_nonempty)
def low (v : Fin 7 → P) (i : Fin 7) : ℝ := normal v i (v i)
noncomputable def high (v : Fin 7 → P) (i : Fin 7) : ℝ := normal v i (v (topSite v i))
noncomputable def midLevel (v : Fin 7 → P) (i : Fin 7) : ℝ := (low v i+high v i)/2
noncomputable def readLevel (v : Fin 7 → P) (i j : Fin 7) : ℝ := normal v i (v j)-midLevel v i

theorem original_normal_bounds (v : Fin 7 → P) (hstrict : strictSides v) (i j : Fin 7) :
    low v i≤normal v i (v j) ∧ normal v i (v j)≤high v i := by
  constructor
  · by_cases h₀ : j=i
    · simp [h₀,low]
    by_cases h₁ : j=i+1
    · rw [h₁,normal_edge_eq]; exact le_rfl
    · have h := hstrict i j h₀ h₁
      have he := normal_diff v i j
      unfold low; linarith
  · exact (Classical.choose_spec (Finset.exists_max_image (Finset.univ : Finset (Fin 7))
      (fun j => normal v i (v j)) Finset.univ_nonempty)).2 j (Finset.mem_univ _)

theorem normal_range_positive (v : Fin 7 → P) (hstrict : strictSides v) (i : Fin 7) :
    low v i<high v i := by
  have hj : i+2≠i := fun h => (show (2:Fin 7)≠0 by decide) (add_left_cancel (h.trans (add_zero i).symm))
  have hj' : i+2≠i+1 := fun h => (show (2:Fin 7)≠1 by decide) (add_left_cancel h)
  have hh := hstrict i (i+2) hj hj'
  have he := normal_diff v i (i+2)
  have hmax := (original_normal_bounds v hstrict i (i+2)).2
  unfold low at *
  linarith

theorem normal_bounds_hull (v : Fin 7 → P) (C : Set P)
    (hC : C=convexHull ℝ (Set.range v)) (hstrict : strictSides v)
    (i : Fin 7) : ∀ z∈C, low v i≤normal v i z ∧ normal v i z≤high v i := by
  let L := normal v i
  let S : Set P := {z | low v i≤L z} ∩ {z | L z≤high v i}
  have hv : Set.range v⊆S := by rintro _ ⟨j,rfl⟩; exact original_normal_bounds v hstrict i j
  have hconv : Convex ℝ S :=
    (convex_halfSpace_ge L.isLinear (low v i)).inter (convex_halfSpace_le L.isLinear (high v i))
  intro z hz
  exact convexHull_min hv hconv (hC ▸ hz)

theorem normal_balanced_at_level (v : Fin 7 → P) (C : Set P)
    (hC : C=convexHull ℝ (Set.range v)) (hstrict : strictSides v)
    (i : Fin 7) (z : P) (hz : normal v i z=midLevel v i) :
    functionalBalanced C z (normal v i) := by
  have hmem (j : Fin 7) : v j∈C := hC.symm ▸ subset_convexHull ℝ _ ⟨j,rfl⟩
  refine ⟨v (topSite v i),hmem _,v i,hmem _,normal_range_positive v hstrict i,?_,?_⟩
  · rw [hz]; unfold midLevel low high; ring
  · exact normal_bounds_hull v C hC hstrict i

/-- No edge can pass from strictly below the midline to strictly above
it, in either direction. Otherwise its interior would balance a
normal with two distinct lower support vertices. -/
theorem no_strict_midline_crossing (v : Fin 7 → P) (C : Set P)
    (hC : C=convexHull ℝ (Set.range v)) (hstrict : strictSides v)
    (hedge : ∀ i, edgeSide C (v i) (v (i+1))) (hc : IsCompact C) (hint : (interior C).Nonempty)
    (hconst : constantBoundary C) (i j : Fin 7) :
    ¬(readLevel v i j<0 ∧ 0<readLevel v i (j+1)) ∧
    ¬(0<readLevel v i j ∧ readLevel v i (j+1)<0) := by
  have hv : Convex ℝ C := by rw [hC]; exact convex_convexHull _ _
  have hmem (k : Fin 7) : v k∈C := hC.symm ▸ subset_convexHull ℝ _ ⟨k,rfl⟩
  have hmin₁ (z : P) (hz : z∈C) : normal v i (v i)≤normal v i z :=
    (normal_bounds_hull v C hC hstrict i z hz).1
  have hmin₂ (z : P) (hz : z∈C) : normal v i (v (i+1))≤normal v i z := by
    rw [normal_edge_eq]; exact hmin₁ z hz
  obtain ⟨f,hf⟩ := strict_edge_chart v C hC hstrict hedge j
  let a := readLevel v i j
  let b := readLevel v i (j+1)
  have hcontr (htype : (a<0 ∧ 0<b) ∨ (0<a ∧ b<0)) : False := by
    let t := a/(a-b)
    have ht : 0<t := by
      rcases htype with ⟨ha,hb⟩|⟨ha,hb⟩
      · exact div_pos_of_neg_of_neg ha (by linarith)
      · exact div_pos ha (by linarith)
    have ht' : t<1 := by
      rcases htype with ⟨ha,hb⟩|⟨ha,hb⟩
      · exact (div_lt_iff_of_neg (show a-b<0 by linarith)).mpr (by linarith)
      · exact (div_lt_iff₀ (show 0<a-b by linarith)).mpr (by linarith)
    have hden : a-b≠0 := by rcases htype with ⟨ha,hb⟩|⟨ha,hb⟩ <;> linarith
    have hcancel : (1-t)*a+t*b=0 := by unfold t; field_simp [hden]; ring
    let x : P := (1-t) • v j+t • v (j+1)
    have hx : normal v i x=midLevel v i := by
      change normal v i ((1-t) • v j+t • v (j+1))=_
      rw [map_add,map_smul,map_smul]
      simp only [smul_eq_mul]
      unfold a b readLevel at hcancel
      linarith
    have hL := normal_balanced_at_level v C hC hstrict i x hx
    have he := original_interior_min_unique C hc hv hint hconst (v j) (v (j+1)) f hf t ht ht'
      (normal v i) hL (v i) (v (i+1)) (hmem i) (hmem (i+1)) hmin₁ hmin₂
    exact (hedge i).2.2.1 he
  exact ⟨fun h=>hcontr (Or.inl h),fun h=>hcontr (Or.inr h)⟩

/-- A discrete cycle with both positive and negative readings and no
strict crossing has at least two distinct zero readings. Choose the
first exit from each sign; their predecessors have opposite signs. -/
theorem two_zero_readings (s : Fin 7 → ℝ)
    (hp : ∃ i,0<s i) (hn : ∃ i,s i<0)
    (h : ∀ i, ¬(s i<0 ∧ 0<s (i+1)) ∧ ¬(0<s i ∧ s (i+1)<0)) :
    ∃ i j : Fin 7, i≠j ∧ s i=0 ∧ s j=0 := by
  obtain ⟨p,hp⟩ := hp
  obtain ⟨q,hq⟩ := hn
  have hP : ∃ n : ℕ, s (p+Fin.ofNat 7 n)≤0 := by
    refine ⟨(q-p).val,?_⟩
    have he : Fin.ofNat 7 (q-p).val=q-p := by simp
    rw [he,add_comm,sub_add_cancel]; exact hq.le
  have hQ : ∃ n : ℕ, 0≤s (q+Fin.ofNat 7 n) := by
    refine ⟨(p-q).val,?_⟩
    have he : Fin.ofNat 7 (p-q).val=p-q := by simp
    rw [he,add_comm,sub_add_cancel]; exact hp.le
  let a := Nat.find hP
  let b := Nat.find hQ
  have ha : s (p+Fin.ofNat 7 a)≤0 := Nat.find_spec hP
  have hb : 0≤s (q+Fin.ofNat 7 b) := Nat.find_spec hQ
  have ha' : a≠0 := by intro he; rw [he] at ha; simp at ha; linarith
  have hb' : b≠0 := by intro he; rw [he] at hb; simp at hb; linarith
  have ha₀ : 0<s (p+Fin.ofNat 7 (a-1)) :=
    lt_of_not_ge (Nat.find_min hP (by omega))
  have hb₀ : s (q+Fin.ofNat 7 (b-1))<0 :=
    lt_of_not_ge (Nat.find_min hQ (by omega))
  let i := p+Fin.ofNat 7 (a-1)
  let j := q+Fin.ofNat 7 (b-1)
  have hi : i+1=p+Fin.ofNat 7 a := by
    unfold i
    rw [add_assoc,Fin.ofNat_add]; simp [show a-1+1=a by omega]
  have hj : j+1=q+Fin.ofNat 7 b := by
    unfold j
    rw [add_assoc,Fin.ofNat_add]; simp [show b-1+1=b by omega]
  have hi₀ : s (i+1)=0 := by
    rw [← hi] at ha
    have hh : ¬s (i+1)<0 := fun hn => (h i).2 ⟨ha₀,hn⟩
    linarith
  have hj₀ : s (j+1)=0 := by
    rw [← hj] at hb
    have hh : ¬0<s (j+1) := fun hp => (h j).1 ⟨hb₀,hp⟩
    linarith
  refine ⟨i+1,j+1,?_,hi₀,hj₀⟩
  intro he
  have he' : i=j := add_right_cancel he
  change 0<s i at ha₀
  change s j<0 at hb₀
  rw [he'] at ha₀
  linarith

theorem two_midline_vertices (v : Fin 7 → P) (C : Set P)
    (hC : C=convexHull ℝ (Set.range v)) (hstrict : strictSides v)
    (hedge : ∀ i, edgeSide C (v i) (v (i+1))) (hc : IsCompact C) (hint : (interior C).Nonempty)
    (hconst : constantBoundary C) (i : Fin 7) :
    ∃ j k : Fin 7, j≠k ∧ readLevel v i j=0 ∧ readLevel v i k=0 := by
  have hpos := normal_range_positive v hstrict i
  apply two_zero_readings (readLevel v i)
  · refine ⟨topSite v i,?_⟩
    change 0<high v i-midLevel v i
    unfold midLevel; linarith
  · refine ⟨i,?_⟩
    change low v i-midLevel v i<0
    unfold midLevel; linarith
  · exact no_strict_midline_crossing v C hC hstrict hedge hc hint hconst i

theorem edgeVector_ne_zero (v : Fin 7 → P) (hedge : ∀ i, edgeSide (convexHull ℝ (Set.range v)) (v i) (v (i+1))) (i : Fin 7) :
    edgeVector v i≠0 := by
  intro h
  exact (hedge i).2.2.1 (sub_eq_zero.mp h).symm

/-- Parallel original edges are measured by one exact determinant,
not by an angular tolerance. -/
def Parallel (v : Fin 7 → P) (i j : Fin 7) : Prop :=
  det2 (edgeVector v i) (edgeVector v j)=0

theorem parallel_symm (v : Fin 7 → P) (i j : Fin 7) : Parallel v i j→Parallel v j i := by
  intro h
  unfold Parallel at *
  rwa [det_antisymm,neg_eq_zero]

theorem det_zero_scalar (u v : P) (hu : u≠0) (h : det2 u v=0) :
    ∃ k : ℝ, v=k • u := by
  by_cases h₁ : u.1=0
  · have h₂ : u.2≠0 := by
      intro he; exact hu (Prod.ext h₁ he)
    have hv : v.1=0 := by
      unfold det2 at h
      rw [h₁,zero_mul,zero_sub,neg_eq_zero] at h
      exact (mul_eq_zero.mp h).resolve_left h₂
    refine ⟨v.2/u.2,?_⟩
    apply Prod.ext
    · change v.1=(v.2/u.2)*u.1; rw [hv,h₁,mul_zero]
    · change v.2=(v.2/u.2)*u.2; field_simp
  · refine ⟨v.1/u.1,?_⟩
    apply Prod.ext
    · change v.1=(v.1/u.1)*u.1; field_simp
    · change v.2=(v.1/u.1)*u.2
      unfold det2 at h
      field_simp [h₁]
      linarith [h]

/-- Distinct parallel edges of a strict cyclic convex polygon point in
opposite directions. Three parallel edge directions are impossible. -/
theorem parallel_negative (v : Fin 7 → P) (hstrict : strictSides v)
    (hedge : ∀ i, edgeSide (convexHull ℝ (Set.range v)) (v i) (v (i+1)))
    (i j : Fin 7) (hij : i≠j) (hpar : Parallel v i j) :
    ∃ k : ℝ, k<0 ∧ edgeVector v j=k • edgeVector v i := by
  have hn₁ : j≠i+1 := by
    intro h
    have hne : i+2≠i := fun he => (show (2:Fin 7)≠0 by decide) (add_left_cancel (he.trans (add_zero i).symm))
    have hne' : i+2≠i+1 := fun he => (show (2:Fin 7)≠1 by decide) (add_left_cancel he)
    have hh := hstrict i (i+2) hne hne'
    have hp := hpar
    rw [h] at hp
    unfold Parallel edgeVector at hp
    rw [add_assoc,show (1:Fin 7)+1=2 by decide] at hp
    have he : det2 (v (i+1)-v i) (v (i+2)-v (i+1))=tri (v i) (v (i+1)) (v (i+2)) := by
      unfold tri det2; simp; ring
    rw [he] at hp
    linarith
  have hn₂ : i≠j+1 := by
    intro h
    have hne : j+2≠j := fun he => (show (2:Fin 7)≠0 by decide) (add_left_cancel (he.trans (add_zero j).symm))
    have hne' : j+2≠j+1 := fun he => (show (2:Fin 7)≠1 by decide) (add_left_cancel he)
    have hh := hstrict j (j+2) hne hne'
    have hp := parallel_symm v i j hpar
    rw [h] at hp
    unfold Parallel edgeVector at hp
    rw [add_assoc,show (1:Fin 7)+1=2 by decide] at hp
    have he : det2 (v (j+1)-v j) (v (j+2)-v (j+1))=tri (v j) (v (j+1)) (v (j+2)) := by
      unfold tri det2; simp; ring
    rw [he] at hp
    linarith
  obtain ⟨k,hk⟩ := det_zero_scalar _ _ (edgeVector_ne_zero v hedge i) hpar
  have h₁ := hstrict i j hij.symm hn₁
  have h₂ := hstrict j i hij hn₂
  have hcalc : tri (v j) (v (j+1)) (v i)= -k*tri (v i) (v (i+1)) (v j) := by
    change det2 (edgeVector v j) (v i-v j)=_
    rw [hk]
    unfold edgeVector tri det2
    simp [smul_eq_mul]; ring
  have hk' : k<0 := by
    rw [hcalc] at h₂
    have hneg : 0< -k := pos_of_mul_pos_left h₂ h₁.le
    linarith
  exact ⟨k,hk',hk⟩

theorem no_three_parallel (v : Fin 7 → P) (hstrict : strictSides v)
    (hedge : ∀ i, edgeSide (convexHull ℝ (Set.range v)) (v i) (v (i+1)))
    (i j k : Fin 7) (hij : i≠j) (hik : i≠k) (hjk : j≠k)
    (hpj : Parallel v i j) (hpk : Parallel v i k) : False := by
  obtain ⟨r,hr,he⟩ := parallel_negative v hstrict hedge i j hij hpj
  obtain ⟨s,hs,he'⟩ := parallel_negative v hstrict hedge i k hik hpk
  have hpar : Parallel v j k := by
    unfold Parallel
    rw [he,he']
    unfold det2; simp [smul_eq_mul]; ring
  obtain ⟨t,ht,ht'⟩ := parallel_negative v hstrict hedge j k hjk hpar
  have heq : (s-t*r) • edgeVector v i=0 := by
    rw [sub_smul,← smul_smul,← he,← ht',← he',sub_self]
  have hn : s-t*r=0 := (smul_eq_zero.mp heq).resolve_right (edgeVector_ne_zero v hedge i)
  nlinarith [mul_pos_of_neg_of_neg ht hr]

/-- A vertex at two support midlevels determines a single unoriented
edge direction. -/
theorem common_midline_parallel (v : Fin 7 → P) (C : Set P)
    (hC : C=convexHull ℝ (Set.range v)) (hc : IsCompact C) (hint : (interior C).Nonempty)
    (hstrict : strictSides v) (hedge : ∀ i, edgeSide C (v i) (v (i+1)))
    (hconst : constantBoundary C) (i k j : Fin 7)
    (hij : readLevel v i j=0) (hkj : readLevel v k j=0) : Parallel v i k := by
  have hv : Convex ℝ C := by rw [hC]; exact convex_convexHull _ _
  obtain ⟨f,hf⟩ := strict_edge_chart v C hC hstrict hedge j
  have hL := normal_balanced_at_level v C hC hstrict i (v j) (sub_eq_zero.mp hij)
  have hM := normal_balanced_at_level v C hC hstrict k (v j) (sub_eq_zero.mp hkj)
  have hL' : functionalBalanced C ((1-0:ℝ) • v j+(0:ℝ) • v (j+1)) (normal v i) := by simpa using hL
  have hM' : functionalBalanced C ((1-0:ℝ) • v j+(0:ℝ) • v (j+1)) (normal v k) := by simpa using hM
  obtain ⟨c,_,he⟩ := original_balanced_proportional C hc hv hint hconst _ _ f hf 0 _ _ hL' hM'
  have h₁ := he (1,0)
  have h₂ := he (0,1)
  change det2 (edgeVector v i) (1,0)=c*det2 (edgeVector v k) (1,0) at h₁
  change det2 (edgeVector v i) (0,1)=c*det2 (edgeVector v k) (0,1) at h₂
  have hx : (edgeVector v i).1=c*(edgeVector v k).1 := by unfold det2 at h₂; simpa using h₂
  have hy : (edgeVector v i).2=c*(edgeVector v k).2 := by unfold det2 at h₁; simp at h₁; linarith
  unfold Parallel det2
  rw [hx,hy]
  ring

/-- Seven directions, each with at most one parallel partner, require
four distinct direction classes. Two disjoint vertices per class
would require eight original vertices. -/
theorem seven_direction_count (P R : Fin 7 → Fin 7 → Prop)
    (_hsym : ∀ i j, P i j→P j i)
    (hn3 : ∀ i j k, i≠j→i≠k→j≠k→P i j→P i k→False)
    (hshare : ∀ i j k, R i k→R j k→P i j)
    (htwo : ∀ i, ∃ j k, j≠k ∧ R i j ∧ R i k) : False := by
  classical
  let Q (i : Fin 7) := Finset.univ.filter (P i)
  let M (i : Fin 7) := Finset.univ.filter (R i)
  have hQ (i : Fin 7) : (Q i).card≤2 := by
    by_cases h : ∃ j, j≠i ∧ P i j
    · obtain ⟨j,hji,hp⟩ := h
      have hsub : Q i⊆{i,j} := by
        intro k hk
        have hpk : P i k := (Finset.mem_filter.mp hk).2
        simp only [Finset.mem_insert,Finset.mem_singleton]
        by_contra! hn
        exact hn3 i j k hji.symm hn.1.symm hn.2.symm hp hpk
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    · have hsub : Q i⊆{i} := by
        intro j hj
        have hp : P i j := (Finset.mem_filter.mp hj).2
        simp only [Finset.mem_singleton]
        by_contra hn
        exact h ⟨j,hn,hp⟩
      exact (Finset.card_le_card hsub).trans (by simp)
  have hM (i : Fin 7) : 2≤(M i).card := by
    obtain ⟨j,k,hjk,hj,hk⟩ := htwo i
    have hsub : ({j,k}:Finset (Fin 7))⊆M i := by
      intro z hz
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl|rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩
    rw [← Finset.card_pair hjk]
    exact Finset.card_le_card hsub
  have hd (i j : Fin 7) (hij : ¬P i j) : Disjoint (M i) (M j) := by
    rw [Finset.disjoint_left]
    intro k hk hk'
    exact hij (hshare i j k (Finset.mem_filter.mp hk).2 (Finset.mem_filter.mp hk').2)
  let i₀ : Fin 7 := 0
  have hlt₁ : (Q i₀).card<(Finset.univ : Finset (Fin 7)).card := by
    simp; exact lt_of_le_of_lt (hQ _) (by decide)
  obtain ⟨i₁,_,hn₁⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt₁
  have h01 : ¬P i₀ i₁ := fun h => hn₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  have hlt₂ : (Q i₀ ∪ Q i₁).card<(Finset.univ : Finset (Fin 7)).card := by
    simp only [Finset.card_univ,Fintype.card_fin]
    have hh := Finset.card_union_le (Q i₀) (Q i₁)
    have h₀ := hQ i₀
    have h₁ := hQ i₁
    omega
  obtain ⟨i₂,_,hn₂⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt₂
  have h02 : ¬P i₀ i₂ := fun h => hn₂ (Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)))
  have h12 : ¬P i₁ i₂ := fun h => hn₂ (Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)))
  have hlt₃ : (Q i₀ ∪ Q i₁ ∪ Q i₂).card<(Finset.univ : Finset (Fin 7)).card := by
    simp only [Finset.card_univ,Fintype.card_fin]
    have hh := Finset.card_union_le (Q i₀) (Q i₁)
    have hh' := Finset.card_union_le (Q i₀ ∪ Q i₁) (Q i₂)
    have h₀ := hQ i₀
    have h₁ := hQ i₁
    have h₂ := hQ i₂
    omega
  obtain ⟨i₃,_,hn₃⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt₃
  have h03 : ¬P i₀ i₃ := fun h => hn₃ (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)))))
  have h13 : ¬P i₁ i₃ := fun h => hn₃ (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)))))
  have h23 : ¬P i₂ i₃ := fun h => hn₃ (Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)))
  have hdis₂ : Disjoint (M i₀ ∪ M i₁) (M i₂) := by
    rw [Finset.disjoint_union_left]; exact ⟨hd _ _ h02,hd _ _ h12⟩
  have hdis₃ : Disjoint (M i₀ ∪ M i₁ ∪ M i₂) (M i₃) := by
    rw [Finset.disjoint_union_left,Finset.disjoint_union_left]
    exact ⟨⟨hd _ _ h03,hd _ _ h13⟩,hd _ _ h23⟩
  have hcard : (M i₀ ∪ M i₁ ∪ M i₂ ∪ M i₃).card≤7 := by
    have hh := Finset.card_le_card (Finset.subset_univ (M i₀ ∪ M i₁ ∪ M i₂ ∪ M i₃))
    simpa using hh
  rw [Finset.card_union_of_disjoint hdis₃,Finset.card_union_of_disjoint hdis₂,
    Finset.card_union_of_disjoint (hd _ _ h01)] at hcard
  have h₀ := hM i₀
  have h₁ := hM i₁
  have h₂ := hM i₂
  have h₃ := hM i₃
  omega

/-- An original strictly convex heptagon cannot have constant
reflected-hull boundary area. Four direction classes would need
eight distinct original vertices. -/
theorem strict_heptagon_not_constant (v : Fin 7 → P) (C : Set P)
    (hC : C=convexHull ℝ (Set.range v)) (hc : IsCompact C) (hint : (interior C).Nonempty)
    (hstrict : strictSides v) (hedge : ∀ i,edgeSide C (v i) (v (i+1))) : ¬ constantBoundary C := by
  intro hconst
  have hedge' : ∀ i,edgeSide (convexHull ℝ (Set.range v)) (v i) (v (i+1)) := hC ▸ hedge
  apply seven_direction_count (Parallel v) (fun i j => readLevel v i j=0)
    (parallel_symm v) (no_three_parallel v hstrict hedge')
  · intro i j k h₁ h₂
    exact common_midline_parallel v C hC hc hint hstrict hedge hconst i j k h₁ h₂
  · exact two_midline_vertices v C hC hstrict hedge hc hint hconst

#print axioms normal_diff
#print axioms normal_edge_eq
#print axioms strict_edge_chart
#print axioms original_normal_bounds
#print axioms normal_range_positive
#print axioms normal_bounds_hull
#print axioms normal_balanced_at_level
#print axioms no_strict_midline_crossing
#print axioms two_zero_readings
#print axioms two_midline_vertices
#print axioms edgeVector_ne_zero
#print axioms parallel_symm
#print axioms det_zero_scalar
#print axioms parallel_negative
#print axioms no_three_parallel
#print axioms common_midline_parallel
#print axioms seven_direction_count
#print axioms strict_heptagon_not_constant
end HeptagonOddDirections
