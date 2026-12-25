import ReflectedSupportingEdge
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

open Set MeasureTheory
open scoped ENNReal
namespace QuadrilateralEdgeStrip
open ReflectedAreaConvexity ReflectedSupportingEdge

/-- In an edge chart, both remaining vertices must lie in the same
width-one shear strip. These are the exact two lower and upper bounds. -/
theorem point_shear_interval (y x k : ℝ) (hy : 0<y) :
    (0≤x-k*y ∧ x-k*y≤1) ↔ (x-1)/y≤k ∧ k≤x/y := by
  rw [div_le_iff₀ hy,le_div_iff₀ hy]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

theorem two_vertex_shear_interval (y x z w : ℝ) (hy : 0<y) (hz : 0<z) :
    (∃ k : ℝ, (0≤x-k*y ∧ x-k*y≤1) ∧ (0≤w-k*z ∧ w-k*z≤1)) ↔
      max ((x-1)/y) ((w-1)/z) ≤ min (x/y) (w/z) := by
  constructor
  · rintro ⟨k,h₁,h₂⟩
    rw [point_shear_interval _ _ _ hy] at h₁
    rw [point_shear_interval _ _ _ hz] at h₂
    exact (max_le h₁.1 h₂.1).trans (le_min h₁.2 h₂.2)
  · intro h
    let k := max ((x-1)/y) ((w-1)/z)
    refine ⟨k, (point_shear_interval _ _ _ hy).mpr ⟨le_max_left _ _, h.trans (min_le_left _ _)⟩,
      (point_shear_interval _ _ _ hz).mpr ⟨le_max_right _ _, h.trans (min_le_right _ _)⟩⟩

/-- Select the endpoint farther from the *actual* diagonal intersection,
retaining the opposite endpoint and the signed ratio. -/
theorem long_end (a c : ℝ) (ha : 0<a) (hc : 0<c) :
    ∃ d o : ℝ, ({d,o}:Set ℝ) = {-a,c} ∧ d≠0 ∧ -1≤o/d ∧ o/d≤0 := by
  by_cases h : c≤a
  · refine ⟨-a,c,rfl,neg_ne_zero.mpr (ne_of_gt ha), ?_, ?_⟩
    rw [div_neg]; have h' : c/a≤1 := (div_le_iff₀ ha).mpr (by simpa using h)
    have h'' := div_nonneg hc.le ha.le
    linarith
    rw [div_neg]; exact neg_nonpos.mpr (div_nonneg hc.le ha.le)
  · refine ⟨c,-a,?_,ne_of_gt hc,?_,?_⟩
    · ext r; simp only [mem_insert_iff,mem_singleton_iff]; tauto
    · rw [neg_div]; have h' : a/c≤1 := (div_le_iff₀ hc).mpr (by simpa using (le_of_not_ge h))
      linarith
    · exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) hc.le

def axes (X Y : Set ℝ) : Set P :=
  (fun x => (x,0)) '' X ∪ (fun y => (0,y)) '' Y

/-- Two axis directions give a genuinely invertible affine chart.
The selected signed endpoints become the endpoints of one edge. -/
noncomputable def edgeLinear (d e : ℝ) (hd : d≠0) (he : e≠0) : P ≃ₗ[ℝ] P where
  toFun p := (-p.1/d-p.2/e,(-p.1/d+p.2/e)/2)
  invFun p := (d*(-p.1/2-p.2),e*(-p.1/2+p.2))
  left_inv p := by apply Prod.ext <;> field_simp <;> ring
  right_inv p := by apply Prod.ext <;> field_simp <;> ring
  map_add' p q := by apply Prod.ext <;> simp <;> ring
  map_smul' c p := by apply Prod.ext <;> simp [smul_eq_mul] <;> ring

noncomputable def edgeChart (d e : ℝ) (hd : d≠0) (he : e≠0) : P ≃ᵃ[ℝ] P :=
  AffineEquiv.ofLinearEquiv (edgeLinear d e hd he) 0 (1,1/2)

theorem edgeChart_formula (d e : ℝ) (hd : d≠0) (he : e≠0) (p : P) :
    edgeChart d e hd he p = (1-p.1/d-p.2/e,(1-p.1/d+p.2/e)/2) := by
  rw [edgeChart,AffineEquiv.ofLinearEquiv_apply]
  simp only [vsub_eq_sub,sub_zero,vadd_eq_add]
  apply Prod.ext <;> simp [edgeLinear] <;> ring

theorem edgeChart_left (d e : ℝ) (hd : d≠0) (he : e≠0) :
    edgeChart d e hd he (d,0)=(0,0) := by
  rw [edgeChart_formula]
  simp [hd]

theorem edgeChart_right (d e : ℝ) (hd : d≠0) (he : e≠0) :
    edgeChart d e hd he (0,e)=(0,1) := by
  rw [edgeChart_formula]
  simp [he]

def strip : Set P := {p | 0≤p.1 ∧ 0≤p.2 ∧ p.2≤1}

theorem strip_convex : Convex ℝ strip := by
  intro p hp q hq a b ha hb hab
  change 0≤p.1 ∧ 0≤p.2 ∧ p.2≤1 at hp
  change 0≤q.1 ∧ 0≤q.2 ∧ q.2≤1 at hq
  change 0≤a*p.1+b*q.1 ∧ 0≤a*p.2+b*q.2 ∧ a*p.2+b*q.2≤1
  exact ⟨add_nonneg (mul_nonneg ha hp.1) (mul_nonneg hb hq.1),
    add_nonneg (mul_nonneg ha hp.2.1) (mul_nonneg hb hq.2.1),
    by nlinarith only [mul_le_mul_of_nonneg_left hp.2.2 ha,
      mul_le_mul_of_nonneg_left hq.2.2 hb,hab]⟩

theorem chart_vertices_strip (d e o p : ℝ) (hd : d≠0) (he : e≠0)
    (ho : -1≤o/d ∧ o/d≤0) (hp : -1≤p/e ∧ p/e≤0) :
    edgeChart d e hd he '' axes {d,o} {e,p} ⊆ strip := by
  rintro _ ⟨v,hv,rfl⟩
  rcases hv with ⟨x,hx,rfl⟩|⟨y,hy,rfl⟩
  · simp only [mem_insert_iff,mem_singleton_iff] at hx
    rcases hx with rfl|rfl
    · rw [edgeChart_left]; norm_num [strip]
    · rw [edgeChart_formula]
      change 0≤1-x/d-0/e ∧ 0≤(1-x/d+0/e)/2 ∧ (1-x/d+0/e)/2≤1
      simp only [zero_div,sub_zero,add_zero]
      constructor
      · linarith [ho.2]
      · constructor <;> linarith [ho.1,ho.2]
  · simp only [mem_insert_iff,mem_singleton_iff] at hy
    rcases hy with rfl|rfl
    · rw [edgeChart_right]; norm_num [strip]
    · rw [edgeChart_formula]
      change 0≤1-0/d-y/e ∧ 0≤(1-0/d+y/e)/2 ∧ (1-0/d+y/e)/2≤1
      simp only [zero_div,sub_zero]
      constructor
      · linarith [hp.2]
      · constructor <;> linarith [hp.1,hp.2]

theorem chart_hull_strip (d e o p : ℝ) (hd : d≠0) (he : e≠0)
    (ho : -1≤o/d ∧ o/d≤0) (hp : -1≤p/e ∧ p/e≤0) :
    edgeChart d e hd he '' convexHull ℝ (axes {d,o} {e,p}) ⊆ strip := by
  change (edgeChart d e hd he).toAffineMap '' convexHull ℝ _ ⊆ _
  rw [AffineMap.image_convexHull]
  exact convexHull_min (chart_vertices_strip d e o p hd he ho hp) strip_convex

/-- No parallel-face hypothesis is needed. Pick the longer end of each
diagonal independently; the two selected vertices are adjacent. -/
theorem diagonal_hull_has_strip (a c b d : ℝ)
    (ha : 0<a) (hc : 0<c) (hb : 0<b) (hd : 0<d) :
    ∃ f : P ≃ᵃ[ℝ] P, ∃ x y : P,
      x ∈ axes {-a,c} {-b,d} ∧ y ∈ axes {-a,c} {-b,d} ∧
      f x=(0,0) ∧ f y=(0,1) ∧
      f '' convexHull ℝ (axes {-a,c} {-b,d}) ⊆ strip := by
  obtain ⟨u,u',hu,hun,hu₁,hu₂⟩ := long_end a c ha hc
  obtain ⟨v,v',hv,hvn,hv₁,hv₂⟩ := long_end b d hb hd
  refine ⟨edgeChart u v hun hvn,(u,0),(0,v),?_,?_,edgeChart_left _ _ _ _,
    edgeChart_right _ _ _ _,?_⟩
  · rw [← hu,← hv]
    exact Or.inl ⟨u,by simp,rfl⟩
  · rw [← hu,← hv]
    exact Or.inr ⟨v,by simp,rfl⟩
  · rw [← hu,← hv]
    exact chart_hull_strip _ _ _ _ _ _ ⟨hu₁,hu₂⟩ ⟨hv₁,hv₂⟩

/-- A chart retains the original displacement while moving the origin. -/
theorem affine_formula (f : P ≃ᵃ[ℝ] P) (p : P) :
    f p=f.linear p+f 0 := by
  simpa [vadd_eq_add] using f.map_vadd 0 p

theorem affine_continuous (f : P ≃ᵃ[ℝ] P) : Continuous f := by
  have he : (f : P → P) = fun p => f.linear p+f 0 := funext (affine_formula f)
  rw [he]
  exact f.linear.toLinearMap.continuous_of_finiteDimensional.add continuous_const

noncomputable def affineHomeo (f : P ≃ᵃ[ℝ] P) : P ≃ₜ P where
  toEquiv := f.toEquiv
  continuous_toFun := affine_continuous f
  continuous_invFun := affine_continuous f.symm

theorem affine_volume (f : P ≃ᵃ[ℝ] P) (S : Set P) :
    volume (f '' S) = ENNReal.ofReal |LinearMap.det f.linear.toLinearMap| * volume S := by
  let _ : Measure.IsAddHaarMeasure (volume : Measure P) := by
    change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
    infer_instance
  have he : (f : P → P) = (fun p : P => p+f 0) ∘ f.linear := funext (affine_formula f)
  rw [he,image_comp,image_add_right,measure_preimage_add_right]
  exact Measure.addHaar_image_linearMap volume f.linear.toLinearMap S

def hullAt (C : Set P) (a : P) : Set P :=
  convexHull ℝ (C ∪ (fun p => (2:ℝ) • a-p) '' C)

theorem affine_reflection (f : P ≃ᵃ[ℝ] P) (a p : P) :
    f ((2:ℝ) • a-p) = (2:ℝ) • f a-f p := by
  rw [affine_formula f,affine_formula f a,affine_formula f p,map_sub,map_smul]
  module

theorem affine_hullAt (f : P ≃ᵃ[ℝ] P) (C : Set P) (a : P) :
    f '' hullAt C a = hullAt (f '' C) (f a) := by
  unfold hullAt
  change f.toAffineMap '' convexHull ℝ _ = _
  rw [AffineMap.image_convexHull]
  change convexHull ℝ (f '' _) = _
  rw [image_union,image_image,image_image]
  have he : (fun p => f ((2:ℝ) • a-p)) = fun p => (2:ℝ) • f a-f p :=
    funext (affine_reflection f a)
  rw [he]

noncomputable def mid (a b : P) : P := (1/2:ℝ) • a+(1/2:ℝ) • b

theorem affine_mid (f : P ≃ᵃ[ℝ] P) (a b : P) :
    f (mid a b)=mid (f a) (f b) := by
  unfold mid
  rw [affine_formula f,affine_formula f a,affine_formula f b,map_add,map_smul,map_smul]
  module

theorem edge_frontier (C : Set P) (hc : IsCompact C) (hside : C ⊆ strip)
    (p : P) (hp : p∈C) (hz : p.1=0) : p∈frontier C := by
  have hs : C ⊆ Ici (0:ℝ) ×ˢ (univ:Set ℝ) := fun x hx => ⟨(hside hx).1,mem_univ _⟩
  rw [frontier, hc.isClosed.closure_eq]
  refine ⟨hp,?_⟩
  intro hi
  have h := interior_mono hs hi
  rw [interior_prod_eq,interior_Ici] at h
  have h' : 0<p.1 := h.1
  linarith

/-- Transfer the strict midpoint drop back to the unchanged original
body and original boundary anchors. -/
theorem affine_strip_strict_drop (C : Set P) (hc : IsCompact C) (hv : Convex ℝ C)
    (hint : (interior C).Nonempty) (f : P ≃ᵃ[ℝ] P) (a b : P)
    (ha : a∈C) (hb : b∈C) (hfa : f a=(0,0)) (hfb : f b=(0,1))
    (hs : f '' C ⊆ strip) :
    a∈frontier C ∧ b∈frontier C ∧ mid a b∈frontier C ∧
    volume (hullAt C (mid a b)) <
      ENNReal.ofReal (1/2)*volume (hullAt C a)+
      ENNReal.ofReal (1/2)*volume (hullAt C b) := by
  let D := f '' C
  have hD : IsCompact D := hc.image (affine_continuous f)
  have hDv : Convex ℝ D := hv.affine_image f.toAffineMap
  have hDi : (interior D).Nonempty := by
    change (interior ((affineHomeo f) '' C)).Nonempty
    rw [← (affineHomeo f).image_interior]
    exact hint.image _
  have hm : mid a b∈C := hv ha hb (by norm_num) (by norm_num) (by norm_num)
  have hfm : f (mid a b)=(0,1/2) := by
    rw [affine_mid,hfa,hfb]
    norm_num [mid]
  have hfront (x : P) (hx : x∈C) (hzero : (f x).1=0) : x∈frontier C := by
    have h := edge_frontier D hD hs (f x) ⟨x,hx,rfl⟩ hzero
    change f x ∈ frontier ((affineHomeo f) '' C) at h
    rw [← (affineHomeo f).image_frontier] at h
    obtain ⟨z,hz,he⟩ := h
    have : z=x := f.injective he
    simpa [this] using hz
  refine ⟨hfront a ha (by rw [hfa]),hfront b hb (by rw [hfb]),hfront (mid a b) hm (by rw [hfm]),?_⟩
  have hstrict := strip_strict_drop D hD hDv hDi 0
    (fun p hp => (hs hp).1) (fun p hp => by simpa using (hs hp).2)
    (show (0,0)∈D from ⟨a,ha,hfa⟩) (show (0,1)∈D from ⟨b,hb,hfb⟩)
  have he (t : ℝ) : reflectedHull D 0 t = hullAt D (0,t) := by
    simp [reflectedHull,hullAt,horizontalAnchor]
  rw [he,he,he,← hfm,← hfa,← hfb] at hstrict
  change volume (hullAt (f '' C) (f (mid a b))) < _ at hstrict
  rw [← affine_hullAt,← affine_hullAt,← affine_hullAt,
    affine_volume,affine_volume,affine_volume] at hstrict
  by_contra! hn
  have hmul : ENNReal.ofReal |LinearMap.det f.linear.toLinearMap| *
      (ENNReal.ofReal (1/2)*volume (hullAt C a)+ENNReal.ofReal (1/2)*volume (hullAt C b)) ≤
      ENNReal.ofReal |LinearMap.det f.linear.toLinearMap| * volume (hullAt C (mid a b)) :=
    mul_le_mul_of_nonneg_left hn (by positivity)
  rw [mul_add] at hmul
  rw [mul_left_comm (ENNReal.ofReal (1/2)),mul_left_comm (ENNReal.ofReal (1/2))] at hstrict
  exact (not_lt_of_ge hmul) hstrict

/-- Every full-dimensional convex quadrilateral specified in its
crossing-diagonal chart has a strict area drop on an actual edge. -/
theorem quadrilateral_strict_drop (a c b d : ℝ)
    (ha : 0<a) (hc : 0<c) (hb : 0<b) (hd : 0<d)
    (g : P ≃ᵃ[ℝ] P) (C : Set P)
    (hC : C=g '' convexHull ℝ (axes {-a,c} {-b,d}))
    (hcompact : IsCompact C) (hint : (interior C).Nonempty) :
    ∃ x y : P, x∈frontier C ∧ y∈frontier C ∧ mid x y∈frontier C ∧
      volume (hullAt C (mid x y)) <
        ENNReal.ofReal (1/2)*volume (hullAt C x)+
        ENNReal.ofReal (1/2)*volume (hullAt C y) := by
  obtain ⟨f,x,y,hx,hy,hfx,hfy,hs⟩ := diagonal_hull_has_strip a c b d ha hc hb hd
  let e := g.symm.trans f
  have hcv : Convex ℝ C := by
    rw [hC]; exact (convex_convexHull _ _).affine_image g.toAffineMap
  have hxC : g x∈C := by rw [hC]; exact ⟨x,subset_convexHull ℝ _ hx,rfl⟩
  have hyC : g y∈C := by rw [hC]; exact ⟨y,subset_convexHull ℝ _ hy,rfl⟩
  have hex : e (g x)=(0,0) := by simp [e,hfx]
  have hey : e (g y)=(0,1) := by simp [e,hfy]
  have hes : e '' C ⊆ strip := by
    rw [hC,image_image]
    simpa [e,Function.comp_def] using hs
  exact ⟨g x,g y,affine_strip_strict_drop C hcompact hcv hint e _ _ hxC hyC hex hey hes⟩

/-- The diagonal intersection is the actual origin and the two diagonal
directions are independent. No choice of an exterior coordinate origin
or of a parallel pair of sides is required. -/
noncomputable def diagonalLinear (u v : P) (h : u.1*v.2-u.2*v.1≠0) : P ≃ₗ[ℝ] P where
  toFun p := (p.1*u.1+p.2*v.1,p.1*u.2+p.2*v.2)
  invFun p := ((v.2*p.1-v.1*p.2)/(u.1*v.2-u.2*v.1),
    (-u.2*p.1+u.1*p.2)/(u.1*v.2-u.2*v.1))
  left_inv p := by
    have h' : v.2*u.1-v.1*u.2≠0 := by convert h using 1; ring
    apply Prod.ext <;> field_simp [h,h'] <;> ring
  right_inv p := by
    have h' : v.2*u.1-v.1*u.2≠0 := by convert h using 1; ring
    apply Prod.ext <;> field_simp [h,h'] <;> ring
  map_add' p q := by apply Prod.ext <;> simp <;> ring
  map_smul' c p := by apply Prod.ext <;> simp [smul_eq_mul] <;> ring

noncomputable def diagonalPlacement (o u v : P) (h : u.1*v.2-u.2*v.1≠0) : P ≃ᵃ[ℝ] P :=
  AffineEquiv.ofLinearEquiv (diagonalLinear u v h) 0 o

theorem diagonalPlacement_formula (o u v : P) (h : u.1*v.2-u.2*v.1≠0) (p : P) :
    diagonalPlacement o u v h p=o+p.1 • u+p.2 • v := by
  rw [diagonalPlacement,AffineEquiv.ofLinearEquiv_apply]
  simp only [vsub_eq_sub,sub_zero,vadd_eq_add]
  apply Prod.ext <;> simp [diagonalLinear,smul_eq_mul] <;> ring

theorem diagonalPlacement_vertices (o u v : P) (h : u.1*v.2-u.2*v.1≠0)
    (a c b d : ℝ) :
    diagonalPlacement o u v h '' axes {-a,c} {-b,d} =
      ({o+(-a) • u,o+c • u,o+(-b) • v,o+d • v} : Set P) := by
  rw [axes,image_union,image_image,image_image]
  ext p
  simp [diagonalPlacement_formula,or_assoc,eq_comm]

/-- The convex quadrilateral in its original coordinates, with genuine
crossing diagonals and positive distances along them. -/
theorem crossing_diagonals_strict_drop (o u v : P) (hdet : u.1*v.2-u.2*v.1≠0)
    (a c b d : ℝ) (ha : 0<a) (hc : 0<c) (hb : 0<b) (hd : 0<d)
    (C : Set P)
    (hC : C=convexHull ℝ ({o+(-a) • u,o+c • u,o+(-b) • v,o+d • v} : Set P))
    (hcompact : IsCompact C) (hint : (interior C).Nonempty) :
    ∃ x y : P, x∈frontier C ∧ y∈frontier C ∧ mid x y∈frontier C ∧
      volume (hullAt C (mid x y)) <
        ENNReal.ofReal (1/2)*volume (hullAt C x)+
        ENNReal.ofReal (1/2)*volume (hullAt C y) := by
  let g := diagonalPlacement o u v hdet
  apply quadrilateral_strict_drop a c b d ha hc hb hd g C _ hcompact hint
  change C=g.toAffineMap '' convexHull ℝ _
  rw [AffineMap.image_convexHull]
  change C=convexHull ℝ (g '' _)
  rw [hC,diagonalPlacement_vertices]

theorem crossing_diagonals_not_constant (o u v : P) (hdet : u.1*v.2-u.2*v.1≠0)
    (a c b d : ℝ) (ha : 0<a) (hc : 0<c) (hb : 0<b) (hd : 0<d)
    (C : Set P)
    (hC : C=convexHull ℝ ({o+(-a) • u,o+c • u,o+(-b) • v,o+d • v} : Set P))
    (hcompact : IsCompact C) (hint : (interior C).Nonempty) :
    ¬ ∃ r : ℝ≥0∞, ∀ x∈frontier C, volume (hullAt C x)=r := by
  rintro ⟨r,hr⟩
  obtain ⟨x,y,hx,hy,hm,hlt⟩ :=
    crossing_diagonals_strict_drop o u v hdet a c b d ha hc hb hd C hC hcompact hint
  rw [hr _ hx,hr _ hy,hr _ hm,← add_mul] at hlt
  have he : ENNReal.ofReal (1/2)+ENNReal.ofReal (1/2)=1 := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  rw [he,one_mul] at hlt
  exact (lt_irrefl r) hlt

#print axioms point_shear_interval
#print axioms two_vertex_shear_interval
#print axioms long_end
#print axioms edgeChart_formula
#print axioms edgeChart_left
#print axioms edgeChart_right
#print axioms strip_convex
#print axioms chart_vertices_strip
#print axioms chart_hull_strip
#print axioms diagonal_hull_has_strip
#print axioms affine_formula
#print axioms affine_continuous
#print axioms affine_volume
#print axioms affine_reflection
#print axioms affine_hullAt
#print axioms affine_mid
#print axioms edge_frontier
#print axioms affine_strip_strict_drop
#print axioms quadrilateral_strict_drop
#print axioms diagonalPlacement_formula
#print axioms diagonalPlacement_vertices
#print axioms crossing_diagonals_strict_drop
#print axioms crossing_diagonals_not_constant
end QuadrilateralEdgeStrip
