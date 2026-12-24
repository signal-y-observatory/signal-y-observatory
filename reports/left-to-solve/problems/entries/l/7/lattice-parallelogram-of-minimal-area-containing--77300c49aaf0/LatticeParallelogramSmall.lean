import LatticeParallelogramFinite

/-! Exact factor-two bounds for triangles and strictly convex cyclic
quadrilaterals. The enclosure is anchored at an original vertex and its
two sides terminate at other original vertices, so lattice recovery is exact. -/
namespace SignalY.LatticeParallelogram
open MeasureTheory Set
open scoped ENNReal
noncomputable section

theorem affine_image_convex (L : Point →ₗ[ℝ] Point) (o : Point) (S : Set Point)
    (h : Convex ℝ S) : Convex ℝ (affineImage L o S) := by
  unfold affineImage
  rw [Set.image_image]
  exact h.affine_image (liftMap L o)

theorem para_convex (o u v : Point) : Convex ℝ (para o u v) := by
  rw [para_square]
  exact affine_image_convex _ _ _ (convex_Icc _ _)

theorem para_origin (a u v : Point) : a ∈ para a u v :=
  ⟨0,⟨le_rfl,zero_le_one⟩,0,⟨le_rfl,zero_le_one⟩,by simp⟩

theorem para_first (a b d : Point) : b ∈ para a (b-a) (d-a) :=
  ⟨1,⟨zero_le_one,le_rfl⟩,0,⟨le_rfl,zero_le_one⟩,by simp⟩

theorem para_second (a b d : Point) : d ∈ para a (b-a) (d-a) :=
  ⟨0,⟨le_rfl,zero_le_one⟩,1,⟨zero_le_one,le_rfl⟩,by simp⟩

theorem basicTri_convex : Convex ℝ basicTri := by
  intro x hx y hy a b ha hb hab
  change 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0+x 1 ≤ 1 at hx
  change 0 ≤ y 0 ∧ 0 ≤ y 1 ∧ y 0+y 1 ≤ 1 at hy
  change 0 ≤ (a • x+b • y) 0 ∧ 0 ≤ (a • x+b • y) 1 ∧
    (a • x+b • y) 0+(a • x+b • y) 1 ≤ 1
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  refine ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1),
    add_nonneg (mul_nonneg ha hx.2.1) (mul_nonneg hb hy.2.1),?_⟩
  nlinarith [mul_le_mul_of_nonneg_left hx.2.2 ha,mul_le_mul_of_nonneg_left hy.2.2 hb]

theorem triangle_convex (a b d : Point) : Convex ℝ (triangle a b d) :=
  affine_image_convex _ _ _ basicTri_convex

theorem triangle_origin (a b d : Point) : a ∈ triangle a b d := by
  refine ⟨_,⟨(0:Point),?_,rfl⟩,?_⟩
  · norm_num [basicTri]
  · simp

theorem triangle_first (a b d : Point) : b ∈ triangle a b d := by
  refine ⟨_,⟨ex,?_,rfl⟩,?_⟩
  · norm_num [basicTri,ex]
  · rw [sideMap_apply]; simp [ex]

theorem triangle_second (a b d : Point) : d ∈ triangle a b d := by
  refine ⟨_,⟨ey,?_,rfl⟩,?_⟩
  · norm_num [basicTri,ey]
  · rw [sideMap_apply]; simp [ey]

theorem triangle_exact_hull (a b d : Point) :
    triangle a b d = convexHull ℝ ({a,b,d}:Set Point) := by
  apply le_antisymm
  · exact triangle_in_convex _ a b d (convex_convexHull ℝ _)
      (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
      (subset_convexHull ℝ _ (by simp))
  · apply convexHull_min _ (triangle_convex a b d)
    intro x hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl
    · exact triangle_origin _ _ _
    · exact triangle_first _ _ _
    · exact triangle_second _ _ _

theorem triangle_factor_two (a b d : Point) :
    convexHull ℝ ({a,b,d}:Set Point) ⊆ para a (b-a) (d-a) ∧
      area (para a (b-a) (d-a)) = 2*area (convexHull ℝ ({a,b,d}:Set Point)) := by
  constructor
  · apply convexHull_min _ (para_convex _ _ _)
    intro x hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl
    · exact para_origin _ _ _
    · exact para_first _ _ _
    · exact para_second _ _ _
  · rw [← triangle_exact_hull,triangle_area,exact_para_area]
    ring

theorem corner_factor_two (S : Set Point) (hf : S.Finite) (a b d : Point)
    (ha : a ∈ S) (hb : b ∈ S) (hd : d ∈ S)
    (hcover : S ⊆ para a (b-a) (d-a)) :
    convexHull ℝ S ⊆ para a (b-a) (d-a) ∧
      area (para a (b-a) (d-a)) ≤ 2*area (convexHull ℝ S) := by
  refine ⟨convexHull_min hcover (para_convex _ _ _),?_⟩
  have htri := triangle_in_convex (convexHull ℝ S) a b d (convex_convexHull ℝ _)
    (subset_convexHull ℝ S ha) (subset_convexHull ℝ S hb) (subset_convexHull ℝ S hd)
  have hle : area (triangle a b d) ≤ area (convexHull ℝ S) :=
    ENNReal.toReal_mono (hf.isCompact_convexHull ℝ).measure_ne_top (measure_mono htri)
  rw [triangle_area] at hle
  rw [exact_para_area]
  linarith

theorem corner_opposite (a b c d : Point) (s t : ℝ)
    (hc : c = a+s • (b-a)+t • (d-a)) (hs : 1 ≤ s) (ht : 1 ≤ t) :
    a ∈ para c (b-c) (d-c) := by
  have hk : 0 < s+t-1 := by linarith
  have hs0 : 0 ≤ s := by linarith
  have ht0 : 0 ≤ t := by linarith
  refine ⟨s/(s+t-1),⟨div_nonneg hs0 hk.le,(div_le_iff₀ hk).2 (by linarith)⟩,
    t/(s+t-1),⟨div_nonneg ht0 hk.le,(div_le_iff₀ hk).2 (by linarith)⟩,?_⟩
  funext i
  have hi := congrFun hc i
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at hi ⊢
  rw [hi]
  field_simp [hk.ne']; ring

theorem corner_left (a b c d : Point) (s t : ℝ)
    (hc : c = a+s • (b-a)+t • (d-a)) (hs : 1 ≤ s)
    (ht : t ≤ 1) (hk : 0 ≤ s+t-1) :
    b ∈ para d (a-d) (c-d) := by
  have hs0 : 0 < s := by linarith
  refine ⟨(s+t-1)/s,⟨div_nonneg hk hs0.le,(div_le_iff₀ hs0).2 (by linarith)⟩,
    1/s,⟨div_nonneg zero_le_one hs0.le,(div_le_iff₀ hs0).2 (by simpa using hs)⟩,?_⟩
  funext i
  have hi := congrFun hc i
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at hi ⊢
  rw [hi]
  field_simp [hs0.ne']; ring

theorem corner_right (a b c d : Point) (s t : ℝ)
    (hc : c = a+s • (b-a)+t • (d-a)) (hs : s ≤ 1)
    (ht : 1 ≤ t) (hk : 0 ≤ s+t-1) :
    d ∈ para b (a-b) (c-b) := by
  have ht0 : 0 < t := by linarith
  refine ⟨(s+t-1)/t,⟨div_nonneg hk ht0.le,(div_le_iff₀ ht0).2 (by linarith)⟩,
    1/t,⟨div_nonneg zero_le_one ht0.le,(div_le_iff₀ ht0).2 (by simpa using ht)⟩,?_⟩
  funext i
  have hi := congrFun hc i
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at hi ⊢
  rw [hi]
  field_simp [ht0.ne']; ring

theorem quad_subset (a b c d : Point) (P : Set Point)
    (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P) (hd : d ∈ P) :
    ({a,b,c,d}:Set Point) ⊆ P := by
  intro x hx
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
  rcases hx with rfl|rfl|rfl|rfl <;> assumption

theorem quad_corner (a b c d : Point) (s t : ℝ)
    (hc : c = a+s • (b-a)+t • (d-a)) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (_hk : 1 ≤ s+t) :
    ∃ o ∈ ({a,b,c,d}:Set Point), ∃ u ∈ ({a,b,c,d}:Set Point),
      ∃ v ∈ ({a,b,c,d}:Set Point),
      ({a,b,c,d}:Set Point) ⊆ para o (u-o) (v-o) := by
  by_cases hs1 : s ≤ 1
  · by_cases ht1 : t ≤ 1
    · exact ⟨a,by simp,b,by simp,d,by simp,
        quad_subset _ _ _ _ _ (para_origin _ _ _) (para_first _ _ _)
          ⟨s,⟨hs,hs1⟩,t,⟨ht,ht1⟩,hc⟩ (para_second _ _ _)⟩
    · exact ⟨b,by simp,a,by simp,c,by simp,
        quad_subset _ _ _ _ _ (para_first _ _ _) (para_origin _ _ _)
          (para_second _ _ _) (corner_right a b c d s t hc hs1 (le_of_not_ge ht1) (by linarith))⟩
  · by_cases ht1 : t ≤ 1
    · exact ⟨d,by simp,a,by simp,c,by simp,
        quad_subset _ _ _ _ _ (para_first _ _ _)
          (corner_left a b c d s t hc (le_of_not_ge hs1) ht1 (by linarith))
          (para_second _ _ _) (para_origin _ _ _)⟩
    · exact ⟨c,by simp,b,by simp,d,by simp,
        quad_subset _ _ _ _ _ (corner_opposite a b c d s t hc (le_of_not_ge hs1) (le_of_not_ge ht1))
          (para_first _ _ _) (para_origin _ _ _) (para_second _ _ _)⟩

theorem quad_factor_two (a b c d : Point) (s t : ℝ)
    (hc : c = a+s • (b-a)+t • (d-a)) (hs : 0 ≤ s) (ht : 0 ≤ t) (hk : 1 ≤ s+t) :
    ∃ o ∈ ({a,b,c,d}:Set Point), ∃ u ∈ ({a,b,c,d}:Set Point),
      ∃ v ∈ ({a,b,c,d}:Set Point),
      convexHull ℝ ({a,b,c,d}:Set Point) ⊆ para o (u-o) (v-o) ∧
      area (para o (u-o) (v-o)) ≤ 2*area (convexHull ℝ ({a,b,c,d}:Set Point)) := by
  obtain ⟨o,ho,u,hu,v,hv,h⟩ := quad_corner a b c d s t hc hs ht hk
  exact ⟨o,ho,u,hu,v,hv,corner_factor_two _ (by simp) o u v ho hu hv h⟩

theorem lattice_sub (x y : ℤ × ℤ) :
    latticePt x-latticePt y = latticePt (x.1-y.1,x.2-y.2) := by
  funext i
  fin_cases i <;> simp [latticePt,Pi.sub_apply,Int.cast_sub]

theorem lattice_triangle_factor_two (a b d : ℤ × ℤ) :
    ∃ o u v : ℤ × ℤ,
      convexHull ℝ ({latticePt a,latticePt b,latticePt d}:Set Point) ⊆
        para (latticePt o) (latticePt u) (latticePt v) ∧
      area (para (latticePt o) (latticePt u) (latticePt v)) =
        2*area (convexHull ℝ ({latticePt a,latticePt b,latticePt d}:Set Point)) := by
  have h := triangle_factor_two (latticePt a) (latticePt b) (latticePt d)
  rw [lattice_sub,lattice_sub] at h
  exact ⟨a,_,_,h⟩

theorem lattice_quad_factor_two (a b c d : ℤ × ℤ) (s t : ℝ)
    (hc : latticePt c = latticePt a+s • (latticePt b-latticePt a)+t • (latticePt d-latticePt a))
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hk : 1 ≤ s+t) :
    ∃ o u v : ℤ × ℤ,
      convexHull ℝ ({latticePt a,latticePt b,latticePt c,latticePt d}:Set Point) ⊆
        para (latticePt o) (latticePt u) (latticePt v) ∧
      area (para (latticePt o) (latticePt u) (latticePt v)) ≤
        2*area (convexHull ℝ ({latticePt a,latticePt b,latticePt c,latticePt d}:Set Point)) := by
  obtain ⟨o,ho,u,hu,v,hv,h⟩ := quad_factor_two (latticePt a) (latticePt b)
    (latticePt c) (latticePt d) s t hc hs ht hk
  have recover : ∀ x ∈ ({latticePt a,latticePt b,latticePt c,latticePt d}:Set Point),
      ∃ z : ℤ × ℤ, x = latticePt z := by
    intro x hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact ⟨a,rfl⟩
    · exact ⟨b,rfl⟩
    · exact ⟨c,rfl⟩
    · exact ⟨d,rfl⟩
  obtain ⟨O,rfl⟩ := recover o ho
  obtain ⟨U,rfl⟩ := recover u hu
  obtain ⟨V,rfl⟩ := recover v hv
  rw [lattice_sub,lattice_sub] at h
  exact ⟨O,_,_,h⟩

theorem quad_turn_coordinates (a b c d : Point)
    (hdet : det2 (b-a) (d-a) ≠ 0)
    (hs : 0 ≤ det2 (c-a) (d-a) / det2 (b-a) (d-a))
    (ht : 0 ≤ det2 (b-a) (c-a) / det2 (b-a) (d-a))
    (hk : 0 ≤ det2 (c-b) (d-b) / det2 (b-a) (d-a)) :
    ∃ s t : ℝ, c = a+s • (b-a)+t • (d-a) ∧ 0 ≤ s ∧ 0 ≤ t ∧ 1 ≤ s+t := by
  let s := firstCoord a (b-a) (d-a) c
  let t := secondCoord a (b-a) (d-a) c
  have hc := coordinates_recover a (b-a) (d-a) c hdet
  change c = a+s • (b-a)+t • (d-a) at hc
  have hh : det2 (c-b) (d-b) = (s+t-1)*det2 (b-a) (d-a) := by
    rw [hc]
    simp [det2,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [hh,mul_div_cancel_right₀ _ hdet] at hk
  exact ⟨s,t,hc,hs,ht,by linarith⟩

theorem cyclic_lattice_quad_factor_two (a b c d : ℤ × ℤ)
    (hdet : det2 (latticePt b-latticePt a) (latticePt d-latticePt a) ≠ 0)
    (hs : 0 ≤ det2 (latticePt c-latticePt a) (latticePt d-latticePt a) /
      det2 (latticePt b-latticePt a) (latticePt d-latticePt a))
    (ht : 0 ≤ det2 (latticePt b-latticePt a) (latticePt c-latticePt a) /
      det2 (latticePt b-latticePt a) (latticePt d-latticePt a))
    (hk : 0 ≤ det2 (latticePt c-latticePt b) (latticePt d-latticePt b) /
      det2 (latticePt b-latticePt a) (latticePt d-latticePt a)) :
    ∃ o u v : ℤ × ℤ,
      convexHull ℝ ({latticePt a,latticePt b,latticePt c,latticePt d}:Set Point) ⊆
        para (latticePt o) (latticePt u) (latticePt v) ∧
      area (para (latticePt o) (latticePt u) (latticePt v)) ≤
        2*area (convexHull ℝ ({latticePt a,latticePt b,latticePt c,latticePt d}:Set Point)) := by
  obtain ⟨s,t,hc,hs',ht',hk'⟩ := quad_turn_coordinates (latticePt a) (latticePt b)
    (latticePt c) (latticePt d) hdet hs ht hk
  exact lattice_quad_factor_two a b c d s t hc hs' ht' hk'

theorem sorted_square_det_bound (a b c : Point)
    (ha : a ∈ Icc (0:Point) 1) (hb : b ∈ Icc (0:Point) 1) (hc : c ∈ Icc (0:Point) 1)
    (hab : a 0 ≤ b 0) (hbc : b 0 ≤ c 0) :
    |det2 (b-a) (c-a)| ≤ 1 := by
  have h1 : 0 ≤ b 0-a 0 := sub_nonneg.mpr hab
  have h2 : 0 ≤ c 0-b 0 := sub_nonneg.mpr hbc
  have h3 : 0 ≤ c 0-a 0 := sub_nonneg.mpr (hab.trans hbc)
  have ha0 : 0 ≤ a 0 := ha.1 0
  have hc0 : c 0 ≤ 1 := hc.2 0
  have ha1 : 0 ≤ a 1 := ha.1 1
  have ha2 : a 1 ≤ 1 := ha.2 1
  have hb1 : 0 ≤ b 1 := hb.1 1
  have hb2 : b 1 ≤ 1 := hb.2 1
  have hc1 : 0 ≤ c 1 := hc.1 1
  have hc2 : c 1 ≤ 1 := hc.2 1
  rw [abs_le]
  simp only [det2,Pi.sub_apply]
  constructor
  · nlinarith [mul_nonneg h1 hc1,mul_nonneg h2 ha1,
      mul_le_mul_of_nonneg_left hb2 h3]
  · nlinarith [mul_le_mul_of_nonneg_left hc2 h1,mul_le_mul_of_nonneg_left ha2 h2,
      mul_nonneg h3 hb1]

theorem det_triangle_swap (a b c : Point) :
    |det2 (b-a) (c-a)| = |det2 (a-b) (c-b)| := by
  have h : det2 (b-a) (c-a) = -det2 (a-b) (c-b) := by
    simp [det2,Pi.sub_apply]; ring
  rw [h,abs_neg]

theorem det_triangle_cycle (a b c : Point) :
    |det2 (b-a) (c-a)| = |det2 (c-b) (a-b)| := by
  congr 1
  simp [det2,Pi.sub_apply]
  ring

theorem det_triangle_swap_last (a b c : Point) :
    |det2 (b-a) (c-a)| = |det2 (c-a) (b-a)| := by
  have h : det2 (b-a) (c-a) = -det2 (c-a) (b-a) := by
    simp [det2,Pi.sub_apply]; ring
  rw [h,abs_neg]

theorem square_det_bound (a b c : Point)
    (ha : a ∈ Icc (0:Point) 1) (hb : b ∈ Icc (0:Point) 1) (hc : c ∈ Icc (0:Point) 1) :
    |det2 (b-a) (c-a)| ≤ 1 := by
  rcases le_total (a 0) (b 0) with hab|hba
  · rcases le_total (b 0) (c 0) with hbc|hcb
    · exact sorted_square_det_bound a b c ha hb hc hab hbc
    · rcases le_total (a 0) (c 0) with hac|hca
      · rw [det_triangle_swap_last a b c]
        exact sorted_square_det_bound a c b ha hc hb hac hcb
      · rw [← det_triangle_cycle c a b]
        exact sorted_square_det_bound c a b hc ha hb hca hab
  · rcases le_total (a 0) (c 0) with hac|hca
    · rw [det_triangle_swap a b c]
      exact sorted_square_det_bound b a c hb ha hc hba hac
    · rcases le_total (b 0) (c 0) with hbc|hcb
      · rw [det_triangle_cycle a b c]
        exact sorted_square_det_bound b c a hb hc ha hbc hca
      · rw [det_triangle_swap a b c,← det_triangle_cycle c b a]
        exact sorted_square_det_bound c b a hc hb ha hcb hba

theorem any_triangle_in_para (a b c o u v : Point)
    (ha : a ∈ para o u v) (hb : b ∈ para o u v) (hc : c ∈ para o u v) :
    2*area (triangle a b c) ≤ area (para o u v) := by
  obtain ⟨sa,hsa,ta,hta,ha'⟩ := ha
  obtain ⟨sb,hsb,tb,htb,hb'⟩ := hb
  obtain ⟨sc,hsc,tc,htc,hc'⟩ := hc
  have hsquare (s t : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
      (![s,t] : Point) ∈ Icc (0:Point) 1 := by
    constructor <;> intro i <;> fin_cases i
    · exact hs.1
    · exact ht.1
    · exact hs.2
    · exact ht.2
  have hbound := square_det_bound ![sa,ta] ![sb,tb] ![sc,tc]
    (hsquare sa ta hsa hta) (hsquare sb tb hsb htb) (hsquare sc tc hsc htc)
  have hdet : det2 (b-a) (c-a) =
      det2 u v * det2 (![sb,tb]-![sa,ta]) (![sc,tc]-![sa,ta]) := by
    rw [ha',hb',hc']
    simp [det2,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [triangle_area,exact_para_area,hdet,abs_mul]
  have hmul := mul_le_of_le_one_right (abs_nonneg (det2 u v)) hbound
  linarith

theorem triangle_enclosure_optimal (a b c o u v : Point)
    (h : convexHull ℝ ({a,b,c}:Set Point) ⊆ para o u v) :
    2*area (convexHull ℝ ({a,b,c}:Set Point)) ≤ area (para o u v) := by
  rw [← triangle_exact_hull]
  exact any_triangle_in_para a b c o u v
    (h (subset_convexHull ℝ _ (by simp))) (h (subset_convexHull ℝ _ (by simp)))
    (h (subset_convexHull ℝ _ (by simp)))

#print axioms affine_image_convex
#print axioms para_convex
#print axioms para_origin
#print axioms para_first
#print axioms para_second
#print axioms basicTri_convex
#print axioms triangle_convex
#print axioms triangle_origin
#print axioms triangle_first
#print axioms triangle_second
#print axioms triangle_exact_hull
#print axioms triangle_factor_two
#print axioms corner_factor_two
#print axioms corner_opposite
#print axioms corner_left
#print axioms corner_right
#print axioms quad_subset
#print axioms quad_corner
#print axioms quad_factor_two
#print axioms lattice_sub
#print axioms lattice_triangle_factor_two
#print axioms lattice_quad_factor_two
#print axioms quad_turn_coordinates
#print axioms cyclic_lattice_quad_factor_two
#print axioms sorted_square_det_bound
#print axioms det_triangle_swap
#print axioms det_triangle_cycle
#print axioms det_triangle_swap_last
#print axioms square_det_bound
#print axioms any_triangle_in_para
#print axioms triangle_enclosure_optimal

end
end SignalY.LatticeParallelogram
