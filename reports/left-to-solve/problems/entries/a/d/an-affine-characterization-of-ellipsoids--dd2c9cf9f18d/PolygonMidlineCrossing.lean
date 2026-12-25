import PolygonCyclicPairing

open Set MeasureTheory
open scoped ENNReal
namespace PolygonMidlineCrossing
open ReflectedAreaConvexity QuadrilateralEdgeStrip PentagonPairRestriction HexagonOppositePairs
open PolygonOddDirections PolygonDirectionCount PolygonCyclicPairing

/-- A point on either vertical side of the normalized box, joined
to the opposite horizontal side, gives a point on the horizontal
midline on the same weak side. -/
theorem box_side_intercept (C : Set P) (hv : Convex ℝ C)
    (hbox : ∀ x∈C, -1≤x.1 ∧ x.1≤1 ∧ -1≤x.2 ∧ x.2≤1)
    (l t b : P) (hl : l∈C) (ht : t∈C) (hb : b∈C)
    (htop : t.2=1) (hbottom : b.2= -1)
    (s : ℝ) (hs : s=1 ∨ s= -1) (hside : l.1=s) :
    ∃ z∈C, z.2=0 ∧ 0≤s*z.1 := by
  have hcalc (u : P) (hu : u∈C) (d : ℝ) (hd : d=1 ∨ d= -1)
      (he : u.2= -d) (hly : l.2=d*|l.2|) :
      ∃ z∈C, z.2=0 ∧ 0≤s*z.1 := by
    let r := |l.2|
    have hr : 0≤r := abs_nonneg _
    have hr₁ : r≤1 := abs_le.mpr ⟨(hbox l hl).2.2.1,(hbox l hl).2.2.2⟩
    have hden : 0<1+r := by linarith
    let a := 1/(1+r)
    let c := r/(1+r)
    have ha : 0≤a := div_nonneg (by norm_num) hden.le
    have hc : 0≤c := div_nonneg hr hden.le
    have hac : a+c=1 := by unfold a c; field_simp
    have hrel : a*r=c := by unfold a c; ring
    have hca : c≤a := div_le_div_of_nonneg_right hr₁ hden.le
    have hsu : -1≤s*u.1 := by
      rcases hs with rfl|rfl
      · simpa using (hbox u hu).1
      · linarith [(hbox u hu).2.1]
    let z := a • l+c • u
    have hz : z∈C := hv hl hu ha hc hac
    refine ⟨z,hz,?_,?_⟩
    · change a*l.2+c*u.2=0
      rw [hly,he]
      change a*(d*r)+c*(-d)=0
      rw [← hrel]; ring
    · change 0≤s*(a*l.1+c*u.1)
      rw [hside]
      have hss : s*s=1 := by rcases hs with rfl|rfl <;> norm_num
      nlinarith [mul_le_mul_of_nonneg_left hsu hc,congrArg (fun x : ℝ => a*x) hss]
  by_cases h : 0≤l.2
  · exact hcalc b hb 1 (Or.inl rfl) (by simpa using hbottom) (by rw [abs_of_nonneg h]; ring)
  · exact hcalc t ht (-1) (Or.inr rfl) (by rw [htop]; norm_num)
      (by rw [abs_of_nonpos (le_of_not_ge h)]; ring)

/-- The center of a bounding box that touches all four sides belongs
to the actual convex carrier. No assumption of central symmetry. -/
theorem box_center (C : Set P) (hv : Convex ℝ C)
    (hbox : ∀ x∈C, -1≤x.1 ∧ x.1≤1 ∧ -1≤x.2 ∧ x.2≤1)
    (l r t b : P) (hl : l∈C) (hr : r∈C) (ht : t∈C) (hb : b∈C)
    (hleft : l.1= -1) (hright : r.1=1) (htop : t.2=1) (hbottom : b.2= -1) :
    (0:P)∈C := by
  obtain ⟨u,hu,hu₂,hu₁⟩ := box_side_intercept C hv hbox l t b hl ht hb htop hbottom (-1) (Or.inr rfl) hleft
  obtain ⟨w,hw,hw₂,hw₁⟩ := box_side_intercept C hv hbox r t b hr ht hb htop hbottom 1 (Or.inl rfl) hright
  have hU : u.1≤0 := by linarith
  have hW : 0≤w.1 := by linarith
  by_cases he : u.1=w.1
  · have h0 : u=0 := Prod.ext (by change u.1=0; linarith) hu₂
    rwa [h0] at hu
  have hd : 0<w.1-u.1 := by
    have hlt : u.1<w.1 := lt_of_le_of_ne (hU.trans hW) he
    linarith
  let a := w.1/(w.1-u.1)
  let c := -u.1/(w.1-u.1)
  have ha : 0≤a := div_nonneg hW hd.le
  have hc : 0≤c := div_nonneg (by linarith) hd.le
  have hac : a+c=1 := by unfold a c; field_simp; ring
  have h := hv hu hw ha hc hac
  have h0 : a • u+c • w=0 := by
    apply Prod.ext
    · change a*u.1+c*w.1=0; unfold a c; field_simp; ring
    · change a*u.2+c*w.2=0; rw [hu₂,hw₂]; ring
  rwa [h0] at h

variable {n : ℕ}
noncomputable def halfwidth (v : Fin (n+3) → P) (i : Fin (n+3)) : ℝ :=
  (high v i-low v i)/2

noncomputable def normalizedNormal (v : Fin (n+3) → P) (i : Fin (n+3)) (z : P) : ℝ :=
  (normal v i z-midLevel v i)/halfwidth v i

theorem halfwidth_positive (v : Fin (n+3) → P) (hs : strictSides v) (i : Fin (n+3)) :
    0<halfwidth v i := by
  unfold halfwidth; linarith [normal_range_positive v hs i]

theorem normalized_bounds (v : Fin (n+3) → P) (C : Set P)
    (hC : C=convexHull ℝ (Set.range v)) (hs : strictSides v) (i : Fin (n+3))
    (z : P) (hz : z∈C) : -1≤normalizedNormal v i z ∧ normalizedNormal v i z≤1 := by
  have hb := normal_bounds_hull v C hC hs i z hz
  have hd := halfwidth_positive v hs i
  unfold normalizedNormal
  constructor
  · apply (le_div_iff₀ hd).mpr
    unfold halfwidth midLevel; linarith
  · apply (div_le_iff₀ hd).mpr
    unfold halfwidth midLevel; linarith

theorem normalized_low (v : Fin (n+3) → P) (hs : strictSides v) (i : Fin (n+3)) :
    normalizedNormal v i (v i)= -1 := by
  have hd := halfwidth_positive v hs i
  unfold normalizedNormal
  apply (div_eq_iff (ne_of_gt hd)).mpr
  unfold halfwidth midLevel low; ring

theorem normalized_high (v : Fin (n+3) → P) (hs : strictSides v) (i : Fin (n+3)) :
    normalizedNormal v i (v (topSite v i))=1 := by
  have hd := halfwidth_positive v hs i
  unfold normalizedNormal
  apply (div_eq_iff (ne_of_gt hd)).mpr
  unfold halfwidth midLevel high; ring

noncomputable def boxRead (v : Fin (n+3) → P) (i k : Fin (n+3)) : P →ᵃ[ℝ] P where
  toFun z := (normalizedNormal v i z,normalizedNormal v k z)
  linear :=
    ((halfwidth v i)⁻¹ • normal v i).prod
      ((halfwidth v k)⁻¹ • normal v k)
  map_vadd' p q := by
    apply Prod.ext
    · change (normal v i (q+p)-midLevel v i)/halfwidth v i =
        (halfwidth v i)⁻¹*normal v i q+(normal v i p-midLevel v i)/halfwidth v i
      rw [map_add]; ring
    · change (normal v k (q+p)-midLevel v k)/halfwidth v k =
        (halfwidth v k)⁻¹*normal v k q+(normal v k p-midLevel v k)/halfwidth v k
      rw [map_add]; ring

/-- Any two original edge-normal midlines meet in the actual hull.
The box is an affine image, and all four side witnesses are original
vertices. -/
theorem midline_intersection (v : Fin (n+3) → P) (C : Set P)
    (hC : C=convexHull ℝ (Set.range v)) (hs : strictSides v) (i k : Fin (n+3)) :
    ∃ z∈C, normal v i z=midLevel v i ∧ normal v k z=midLevel v k := by
  let f := boxRead v i k
  let B := f '' C
  have hv : Convex ℝ C := by rw [hC]; exact convex_convexHull _ _
  have hcv : Convex ℝ B := hv.affine_image f
  have hmem (j : Fin (n+3)) : v j∈C := hC.symm ▸ subset_convexHull ℝ _ ⟨j,rfl⟩
  have hb : ∀ x∈B,-1≤x.1 ∧ x.1≤1 ∧ -1≤x.2 ∧ x.2≤1 := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨(normalized_bounds v C hC hs i z hz).1,(normalized_bounds v C hC hs i z hz).2,
      (normalized_bounds v C hC hs k z hz).1,(normalized_bounds v C hC hs k z hz).2⟩
  have hcenter : (0:P)∈B :=
    box_center B hcv hb (f (v i)) (f (v (topSite v i))) (f (v (topSite v k))) (f (v k))
      ⟨_,hmem _,rfl⟩ ⟨_,hmem _,rfl⟩ ⟨_,hmem _,rfl⟩ ⟨_,hmem _,rfl⟩
      (normalized_low v hs i) (normalized_high v hs i) (normalized_high v hs k) (normalized_low v hs k)
  obtain ⟨z,hz,he⟩ := hcenter
  refine ⟨z,hz,?_,?_⟩
  · have h := congrArg Prod.fst he
    change normalizedNormal v i z=0 at h
    unfold normalizedNormal at h
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp h).resolve_right (ne_of_gt (halfwidth_positive v hs i)))
  · have h := congrArg Prod.snd he
    change normalizedNormal v k z=0 at h
    unfold normalizedNormal at h
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp h).resolve_right (ne_of_gt (halfwidth_positive v hs k)))

#print axioms boxRead
#print axioms midline_intersection
#print axioms box_side_intercept
#print axioms box_center
#print axioms halfwidth_positive
#print axioms normalized_bounds
#print axioms normalized_low
#print axioms normalized_high

/-- Distinct original cyclic vertices cannot be the same point. -/
theorem vertex_injective (v : Fin (n+3) → P) (hs : strictSides v)
    (hedge : ∀ i, edgeSide (convexHull ℝ (Set.range v)) (v i) (v (i+1))) :
    Function.Injective v := by
  intro j k he
  by_contra hne
  by_cases hk : k=j+1
  · rw [hk] at he; exact (hedge j).2.2.1 he
  · have h := hs j k (fun h=>hne h.symm) hk
    rw [← he] at h
    unfold tri det2 at h
    simp at h

/-- A strict cyclic vertex cannot lie inside a segment joining
distinct points of the original hull. Two incident supporting
normals retain it uniquely. -/
theorem vertex_extreme (v : Fin (n+3) → P) (C : Set P)
    (hC : C=convexHull ℝ (Set.range v)) (hs : strictSides v)
    (j : Fin (n+3)) (x y : P) (hx : x∈C) (hy : y∈C)
    (a : ℝ) (ha : 0<a) (ha₁ : a<1)
    (he : v j=(1-a) • x+a • y) : x=v j ∧ y=v j := by
  let k := j-1
  have hk : k+1=j := by unfold k; exact sub_add_cancel j 1
  have hL (i : Fin (n+3)) (hm : normal v i (v j)=low v i) :
      normal v i x=normal v i (v j) ∧ normal v i y=normal v i (v j) := by
    have hX := (normal_bounds_hull v C hC hs i x hx).1
    have hY := (normal_bounds_hull v C hC hs i y hy).1
    rw [← hm] at hX hY
    have hEq := congrArg (normal v i) he
    rw [map_add,map_smul,map_smul] at hEq
    simp only [smul_eq_mul] at hEq
    constructor
    · apply le_antisymm _ hX
      by_contra! hbad
      have hpos := mul_pos (sub_pos.mpr ha₁) (sub_pos.mpr hbad)
      have hnon := mul_nonneg ha.le (sub_nonneg.mpr hY)
      nlinarith
    · apply le_antisymm _ hY
      by_contra! hbad
      have hpos := mul_pos ha (sub_pos.mpr hbad)
      have hnon := mul_nonneg (sub_nonneg.mpr ha₁.le) (sub_nonneg.mpr hX)
      nlinarith
  have h₁ := hL j rfl
  have h₂ := hL k (by rw [← hk]; exact normal_edge_eq v k)
  have hd : 0<det2 (edgeVector v k) (edgeVector v j) := by
    rw [← hk]; exact turn_positive v hs k
  have hunique (z : P) (hz₁ : normal v j z=normal v j (v j))
      (hz₂ : normal v k z=normal v k (v j)) : z=v j := by
    let w := z-v j
    have hA : det2 (edgeVector v k) w=0 := by
      change normal v k (z-v j)=0; rw [map_sub,hz₂,sub_self]
    have hB : det2 (edgeVector v j) w=0 := by
      change normal v j (z-v j)=0; rw [map_sub,hz₁,sub_self]
    have hvec : det2 (edgeVector v k) (edgeVector v j) • w =
        (-(det2 (edgeVector v j) w)) • edgeVector v k+
        det2 (edgeVector v k) w • edgeVector v j := by
      apply Prod.ext <;> simp [det2,smul_eq_mul] <;> ring
    rw [hA,hB,neg_zero,zero_smul,zero_smul,add_zero] at hvec
    exact sub_eq_zero.mp ((smul_eq_zero.mp hvec).resolve_left (ne_of_gt hd))
  exact ⟨hunique x h₁.1 h₂.1,hunique y h₁.2 h₂.2⟩

/-- If the normal vanishes on two displacement vectors, both lie
on the same one-dimensional direction. The original vertex pair
therefore supplies an exact affine coordinate for any point on
its midline. -/
theorem midline_parameter (v : Fin (n+3) → P) (hs : strictSides v)
    (hedge : ∀ i, edgeSide (convexHull ℝ (Set.range v)) (v i) (v (i+1)))
    (i j k : Fin (n+3)) (hjk : j≠k) (z : P)
    (hj : readLevel v i j=0) (hk : readLevel v i k=0)
    (hz : normal v i z=midLevel v i) :
    ∃ t : ℝ, z=(1-t) • v j+t • v k := by
  have hj' := sub_eq_zero.mp hj
  have hk' := sub_eq_zero.mp hk
  have ha : det2 (edgeVector v i) (v k-v j)=0 := by
    change normal v i (v k-v j)=0
    rw [map_sub,hj',hk',sub_self]
  have hb : det2 (edgeVector v i) (z-v j)=0 := by
    change normal v i (z-v j)=0
    rw [map_sub,hj',hz,sub_self]
  obtain ⟨r,hr⟩ := det_zero_scalar _ _ (edgeVector_ne_zero v hedge i) ha
  obtain ⟨s,hs'⟩ := det_zero_scalar _ _ (edgeVector_ne_zero v hedge i) hb
  have hrne : r≠0 := by
    intro he; rw [he,zero_smul] at hr
    exact hjk (vertex_injective v hs hedge (sub_eq_zero.mp hr).symm)
  have hrw : (s/r) • (v k-v j)=z-v j := by
    rw [hr,smul_smul,div_mul_cancel₀ _ hrne,← hs']
  refine ⟨s/r,?_⟩
  have he := congrArg (fun x : P => x+v j) hrw
  rw [sub_add_cancel,smul_sub] at he
  rw [sub_smul,one_smul]
  abel_nf at he ⊢
  exact he.symm

/-- Two distinct original vertices on one midline recover its
entire intersection with the convex hull, not just a subsegment. -/
theorem midline_exact_segment (v : Fin (n+3) → P) (C : Set P)
    (hC : C=convexHull ℝ (Set.range v)) (hs : strictSides v)
    (hedge : ∀ i, edgeSide C (v i) (v (i+1)))
    (i j k : Fin (n+3)) (hjk : j≠k) (hj : readLevel v i j=0) (hk : readLevel v i k=0)
    (z : P) (hz : z∈C) (hzlevel : normal v i z=midLevel v i) :
    ∃ t : ℝ, 0≤t ∧ t≤1 ∧ z=(1-t) • v j+t • v k := by
  have hedge' : ∀ i,edgeSide (convexHull ℝ (Set.range v)) (v i) (v (i+1)) := hC ▸ hedge
  obtain ⟨t,ht⟩ := midline_parameter v hs hedge' i j k hjk z hj hk hzlevel
  have hmem (l : Fin (n+3)) : v l∈C := hC.symm ▸ subset_convexHull ℝ _ ⟨l,rfl⟩
  have ht₀ : 0≤t := by
    by_contra! hh
    let a := -t/(1-t)
    have hden : 1-t≠0 := by linarith
    have ha : 0<a := div_pos (by linarith) (by linarith)
    have ha₁ : a<1 := (div_lt_iff₀ (by linarith : 0<1-t)).mpr (by linarith)
    have he : v j=(1-a) • z+a • v k := by
      rw [ht]
      apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;>
        unfold a <;> field_simp [hden] <;> ring
    have hh' := (vertex_extreme v C hC hs j z (v k) hz (hmem k) a ha ha₁ he).2
    exact hjk (vertex_injective v hs hedge' hh'.symm)
  have ht₁ : t≤1 := by
    by_contra! hh
    let a := 1/t
    have hden : t≠0 := by linarith
    have ha : 0<a := div_pos (by norm_num) (by linarith)
    have ha₁ : a<1 := (div_lt_iff₀ (by linarith : 0<t)).mpr (by linarith)
    have he : v k=(1-a) • v j+a • z := by
      rw [ht]
      apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;>
        unfold a <;> field_simp [hden] <;> ring
    have hh' := (vertex_extreme v C hC hs k (v j) z (hmem j) hz a ha ha₁ he).1
    exact hjk (vertex_injective v hs hedge' hh')
  exact ⟨t,ht₀,ht₁,ht⟩

/-- Every distinct midline direction crosses every other one's chord
strictly between its two original vertices. In particular its
endpoints have opposite signed readings in the other direction. -/
theorem distinct_midline_chords_cross (v : Fin (n+3) → P) (C : Set P)
    (hC : C=convexHull ℝ (Set.range v)) (hc : IsCompact C) (hint : (interior C).Nonempty)
    (hs : strictSides v) (hedge : ∀ i,edgeSide C (v i) (v (i+1)))
    (hconst : constantBoundary C) (i k j l : Fin (n+3))
    (hnpar : ¬Parallel v i k) (hjl : j≠l)
    (hj : readLevel v k j=0) (hl : readLevel v k l=0) :
    (readLevel v i j<0 ∧ 0<readLevel v i l) ∨
    (0<readLevel v i j ∧ readLevel v i l<0) := by
  obtain ⟨z,hz,hzi,hzk⟩ := midline_intersection v C hC hs i k
  obtain ⟨t,ht,ht₁,he⟩ := midline_exact_segment v C hC hs hedge k j l hjl hj hl z hz hzk
  have hjne : readLevel v i j≠0 := fun h =>
    hnpar (common_midline_parallel v C hC hc hint hs hedge hconst i k j h hj)
  have hlne : readLevel v i l≠0 := fun h =>
    hnpar (common_midline_parallel v C hC hc hint hs hedge hconst i k l h hl)
  have hcalc : (1-t)*readLevel v i j+t*readLevel v i l=0 := by
    rw [he,map_add,map_smul,map_smul] at hzi
    simp only [smul_eq_mul] at hzi
    unfold readLevel
    nlinarith [congrArg (fun c : ℝ => c*midLevel v i) (show 1-t+t=1 by ring)]
  have htpos : 0<t := by
    by_contra! hh
    have he₀ : t=0 := by linarith
    rw [he₀] at hcalc
    simp at hcalc
    exact hjne hcalc
  have htlt : t<1 := by
    by_contra! hh
    have he₁ : t=1 := by linarith
    rw [he₁] at hcalc
    simp at hcalc
    exact hlne hcalc
  rcases lt_or_gt_of_ne hjne with hj'|hj'
  · left; refine ⟨hj',?_⟩
    by_contra! hbad
    have hneg := mul_neg_of_pos_of_neg (sub_pos.mpr htlt) hj'
    have hn := mul_nonpos_of_nonneg_of_nonpos ht hbad
    linarith
  · right; refine ⟨hj',?_⟩
    by_contra! hbad
    have hpos := mul_pos (sub_pos.mpr htlt) hj'
    have hn := mul_nonneg ht hbad
    linarith

#print axioms vertex_injective
#print axioms vertex_extreme
#print axioms midline_parameter
#print axioms midline_exact_segment
#print axioms distinct_midline_chords_cross

end PolygonMidlineCrossing
