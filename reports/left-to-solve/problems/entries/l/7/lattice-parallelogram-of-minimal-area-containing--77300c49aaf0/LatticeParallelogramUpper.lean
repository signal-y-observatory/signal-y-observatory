import LatticeParallelogramAffine

/-! Diameter strip and the factor-four enclosure.  The width and height
are measured in a shared affine chart, with the original extreme vertices
retained; no arbitrary rounding of lattice points is used. -/
namespace SignalY.LatticeParallelogram
open MeasureTheory Set
open scoped ENNReal
noncomputable section

def ex : Point := ![1,0]
def ey : Point := ![0,1]

def sqdist (x y : Point) : ℝ := (x 0-y 0)^2+(x 1-y 1)^2
def along (a b x : Point) : ℝ :=
  ((x 0-a 0)*(b 0-a 0)+(x 1-a 1)*(b 1-a 1))/sqdist a b

theorem diameter_along (a b x : Point) (h : 0 < sqdist a b)
    (ha : sqdist x a ≤ sqdist a b) (hb : sqdist x b ≤ sqdist a b) :
    along a b x ∈ Icc (0:ℝ) 1 := by
  have hxa : 0 ≤ sqdist x a := by unfold sqdist; positivity
  have hxb : 0 ≤ sqdist x b := by unfold sqdist; positivity
  unfold along
  constructor
  · apply div_nonneg _ h.le
    unfold sqdist at ha hb hxa hxb
    nlinarith
  · apply (div_le_iff₀ h).2
    unfold sqdist at *
    nlinarith

theorem strip_enclosure (F : Set Point) (c d : Point)
    (hc : c 0 ∈ Icc (0:ℝ) 1) (hd : d 0 ∈ Icc (0:ℝ) 1)
    (hheight : c 1 < d 1)
    (hstrip : ∀ x ∈ F, x 0 ∈ Icc (0:ℝ) 1 ∧ x 1 ∈ Icc (c 1) (d 1)) :
    F ⊆ para (c-ex) ((2:ℝ) • ex) (d-c) := by
  intro x hx
  obtain ⟨⟨hx0,hx1⟩,⟨hy0,hy1⟩⟩ := hstrip x hx
  let t : ℝ := (x 1-c 1)/(d 1-c 1)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hy0) (sub_nonneg.mpr hheight.le)
  have ht1 : t ≤ 1 := (div_le_iff₀ (sub_pos.mpr hheight)).2 (by linarith)
  have hty : t*(d 1-c 1) = x 1-c 1 := div_mul_cancel₀ _ (sub_ne_zero.mpr hheight.ne')
  let m : ℝ := (1-t)*c 0+t*d 0
  have hm0 : 0 ≤ m := add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) hc.1) (mul_nonneg ht0 hd.1)
  have hm1 : m ≤ 1 := by
    dsimp [m]
    calc
      _ ≤ (1-t)*1+t*1 := add_le_add (mul_le_mul_of_nonneg_left hc.2 (sub_nonneg.mpr ht1))
        (mul_le_mul_of_nonneg_left hd.2 ht0)
      _ = 1 := by ring
  let s : ℝ := (x 0-m+1)/2
  refine ⟨s,⟨?_,?_⟩,t,⟨ht0,ht1⟩,?_⟩
  · dsimp [s]; linarith
  · dsimp [s]; linarith
  · funext i
    fin_cases i
    · simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      change x 0 = c 0-1+s*((2:ℝ)*1)+t*(d 0-c 0)
      dsimp [s,m]; ring
    · simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      change x 1 = c 1-0+s*((2:ℝ)*0)+t*(d 1-c 1)
      linarith

theorem strip_enclosure_area (c d : Point) (h : c 1 ≤ d 1) :
    area (para (c-ex) ((2:ℝ) • ex) (d-c)) = 2*(d 1-c 1) := by
  rw [exact_para_area]
  simp [det2, ex, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, abs_of_nonneg (sub_nonneg.mpr h)]

def basicTri : Set Point := {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0+x 1 ≤ 1}
def upperTri : Set Point := {x | x 0 ≤ 1 ∧ x 1 ≤ 1 ∧ 1 ≤ x 0+x 1}

theorem triangle_union : basicTri ∪ upperTri = Icc (0:Point) 1 := by
  ext x
  constructor
  · intro h
    have h' : (0 ≤ x 0 ∧ x 0 ≤ 1) ∧ (0 ≤ x 1 ∧ x 1 ≤ 1) := by
      rcases h with h|h
      · change 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0+x 1 ≤ 1 at h
        exact ⟨⟨h.1,by linarith [h.2.1,h.2.2]⟩,⟨h.2.1,by linarith [h.1,h.2.2]⟩⟩
      · change x 0 ≤ 1 ∧ x 1 ≤ 1 ∧ 1 ≤ x 0+x 1 at h
        exact ⟨⟨by linarith [h.2.1,h.2.2],h.1⟩,⟨by linarith [h.1,h.2.2],h.2.1⟩⟩
    constructor <;> intro i <;> fin_cases i
    · exact h'.1.1
    · exact h'.2.1
    · exact h'.1.2
    · exact h'.2.2
  · intro hx
    have h0 := hx.1 (0:Fin 2)
    have h1 := hx.1 (1:Fin 2)
    have h2 := hx.2 (0:Fin 2)
    have h3 := hx.2 (1:Fin 2)
    rcases le_total (x 0+x 1) 1 with h|h
    · exact Or.inl ⟨h0,h1,h⟩
    · exact Or.inr ⟨h2,h3,h⟩

theorem zero_det_image_volume (o u v : Point) (S : Set Point) (h : det2 u v = 0) :
    volume (affineImage (sideMap u v) o S) = 0 := by
  unfold affineImage
  rw [Set.image_add_left, measure_preimage_add, Measure.addHaar_image_linearMap,sideMap_det,h]
  simp

theorem triangle_overlap_null : volume (basicTri ∩ upperTri) = 0 := by
  have hs : basicTri ∩ upperTri ⊆ affineImage (sideMap ![1,-1] 0) ey univ := by
    intro x hx
    have he : x 0+x 1 = 1 := le_antisymm hx.1.2.2 hx.2.2.2
    refine ⟨sideMap ![1,-1] 0 ![x 0,0],⟨![x 0,0],mem_univ _,rfl⟩,?_⟩
    rw [sideMap_apply]
    funext i
    fin_cases i <;> simp [ey, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> linarith
  apply le_antisymm _ bot_le
  exact (measure_mono hs).trans_eq (zero_det_image_volume _ _ _ _ (by simp [det2]))

theorem basicTri_closed : IsClosed basicTri := by
  unfold basicTri
  exact (isClosed_le continuous_const (continuous_apply 0)).inter
    ((isClosed_le continuous_const (continuous_apply 1)).inter
      (isClosed_le ((continuous_apply 0).add (continuous_apply 1)) continuous_const))

theorem upperTri_closed : IsClosed upperTri := by
  unfold upperTri
  exact (isClosed_le (continuous_apply 0) continuous_const).inter
    ((isClosed_le (continuous_apply 1) continuous_const).inter
      (isClosed_le continuous_const ((continuous_apply 0).add (continuous_apply 1))))

theorem upperTri_reflection : upperTri = affineImage (sideMap (-ex) (-ey)) (1:Point) basicTri := by
  ext x
  constructor
  · intro hx
    change x 0 ≤ 1 ∧ x 1 ≤ 1 ∧ 1 ≤ x 0+x 1 at hx
    refine ⟨sideMap (-ex) (-ey) ![1-x 0,1-x 1],⟨![1-x 0,1-x 1],?_,rfl⟩,?_⟩
    · change 0 ≤ 1-x 0 ∧ 0 ≤ 1-x 1 ∧ (1-x 0)+(1-x 1) ≤ 1
      constructor
      · linarith [hx.1]
      · constructor <;> linarith [hx.2.1,hx.2.2]
    · rw [sideMap_apply]
      funext i
      fin_cases i <;> simp [ex,ey,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.neg_apply]
  · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
    change 0 ≤ z 0 ∧ 0 ≤ z 1 ∧ z 0+z 1 ≤ 1 at hz
    rw [sideMap_apply]
    change _ ≤ 1 ∧ _ ≤ 1 ∧ 1 ≤ _
    simp [ex,ey,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.neg_apply]
    constructor
    · linarith [hz.1]
    · constructor <;> linarith [hz.2.1,hz.2.2]

theorem basicTri_area : area basicTri = 1/2 := by
  have hv : volume (Icc (0:Point) 1) = 1 := by rw [Real.volume_Icc_pi]; simp
  have hsum := measure_union_add_inter (μ:=volume) basicTri upperTri_closed.measurableSet
  rw [triangle_union,triangle_overlap_null,add_zero,hv] at hsum
  have hfin1 : volume basicTri ≠ ∞ := by
    intro h
    rw [h,top_add] at hsum
    exact ENNReal.one_ne_top hsum
  have hfin2 : volume upperTri ≠ ∞ := by
    intro h
    rw [h,add_top] at hsum
    exact ENNReal.one_ne_top hsum
  have hreal := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_one,ENNReal.toReal_add hfin1 hfin2] at hreal
  have heq : area upperTri = area basicTri := by
    rw [upperTri_reflection,affine_area,sideMap_det]
    simp [det2,ex,ey]
  change 1 = area basicTri+area upperTri at hreal
  linarith

noncomputable def triangle (a b c : Point) : Set Point :=
  affineImage (sideMap (b-a) (c-a)) a basicTri

theorem triangle_area (a b c : Point) :
    area (triangle a b c) = |det2 (b-a) (c-a)|/2 := by
  rw [triangle,affine_area,sideMap_det,basicTri_area]
  ring

theorem triangle_compact (a b c : Point) : IsCompact (triangle a b c) := by
  have hsub : basicTri ⊆ Icc (0:Point) 1 := by
    rw [← triangle_union]; exact subset_union_left
  have hcompact : IsCompact basicTri := isCompact_Icc.of_isClosed_subset basicTri_closed hsub
  unfold triangle affineImage
  exact (hcompact.image (sideMap (b-a) (c-a)).continuous_of_finiteDimensional).image
    (continuous_const.add continuous_id)

theorem triangle_in_convex (F : Set Point) (a b c : Point) (hf : Convex ℝ F)
    (ha : a ∈ F) (hb : b ∈ F) (hc : c ∈ F) : triangle a b c ⊆ F := by
  rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
  change 0 ≤ z 0 ∧ 0 ≤ z 1 ∧ z 0+z 1 ≤ 1 at hz
  rw [sideMap_apply]
  have hsum : ∑ i : Fin 3, (![1-z 0-z 1,z 0,z 1] : Fin 3 → ℝ) i = 1 := by
    simp [Fin.sum_univ_succ]
  have hmem := hf.sum_mem (t:=Finset.univ) (w:=![1-z 0-z 1,z 0,z 1])
    (z:=![a,b,c]) (by intro i _; fin_cases i <;> simp <;> linarith [hz.1,hz.2.1,hz.2.2])
    hsum (by
      intro i _
      fin_cases i
      · exact ha
      · exact hb
      · exact hc)
  -- expand the three barycentric terms into the original affine formula
  convert hmem using 1
  funext i
  simp [Fin.sum_univ_succ, Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem opposite_triangles_null (c d : Point) (hc : c 1 ≤ 0) (hd : 0 ≤ d 1) :
    volume (triangle 0 ex c ∩ triangle 0 ex d) = 0 := by
  have hs : triangle 0 ex c ∩ triangle 0 ex d ⊆ affineImage (sideMap ex 0) 0 univ := by
    intro x hx
    obtain ⟨_,⟨z,hz,rfl⟩,he⟩ := hx.1
    obtain ⟨_,⟨w,hw,rfl⟩,he'⟩ := hx.2
    have hz1 : 0 ≤ z 1 := hz.2.1
    have hw1 : 0 ≤ w 1 := hw.2.1
    have hy : x 1 = z 1*c 1 := by
      rw [← he,sideMap_apply]
      simp only [sub_zero,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,zero_add]
      rw [show ex 1 = 0 by rfl, mul_zero,zero_add]
    have hy' : x 1 = w 1*d 1 := by
      rw [← he',sideMap_apply]
      simp only [sub_zero,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,zero_add]
      rw [show ex 1 = 0 by rfl, mul_zero,zero_add]
    have h0 : x 1 = 0 := le_antisymm
      (by rw [hy]; exact mul_nonpos_of_nonneg_of_nonpos hz1 hc)
      (by rw [hy']; exact mul_nonneg hw1 hd)
    refine ⟨sideMap ex 0 ![x 0,0],⟨![x 0,0],mem_univ _,rfl⟩,?_⟩
    rw [sideMap_apply]
    funext i
    fin_cases i <;> simp [ex,Pi.add_apply,Pi.smul_apply,smul_eq_mul,h0]
  apply le_antisymm _ bot_le
  exact (measure_mono hs).trans_eq (zero_det_image_volume _ _ _ _ (by simp [det2]))

theorem height_area_lower (F : Set Point) (c d : Point)
    (hf : Convex ℝ F) (hfinite : volume F ≠ ∞)
    (ha : (0:Point) ∈ F) (hb : ex ∈ F) (hcF : c ∈ F) (hdF : d ∈ F)
    (hc : c 1 ≤ 0) (hd : 0 ≤ d 1) :
    (d 1-c 1)/2 ≤ area F := by
  have hsub : triangle 0 ex c ∪ triangle 0 ex d ⊆ F :=
    union_subset (triangle_in_convex F 0 ex c hf ha hb hcF)
      (triangle_in_convex F 0 ex d hf ha hb hdF)
  have hsum := measure_union_add_inter (μ:=volume) (triangle 0 ex c)
    (triangle_compact 0 ex d).measurableSet
  rw [opposite_triangles_null c d hc hd,add_zero] at hsum
  have hfinC : volume (triangle 0 ex c) ≠ ∞ := (triangle_compact 0 ex c).measure_ne_top
  have hfinD : volume (triangle 0 ex d) ≠ ∞ := (triangle_compact 0 ex d).measure_ne_top
  have htoreal := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_add hfinC hfinD] at htoreal
  change area (triangle 0 ex c ∪ triangle 0 ex d) =
    area (triangle 0 ex c) + area (triangle 0 ex d) at htoreal
  have hle : area (triangle 0 ex c ∪ triangle 0 ex d) ≤ area F :=
    ENNReal.toReal_mono hfinite (measure_mono hsub)
  rw [triangle_area,triangle_area] at htoreal
  simp [det2,ex,abs_of_nonpos hc,abs_of_nonneg hd] at htoreal
  change area (triangle 0 ex c ∪ triangle 0 ex d) = -c 1/2+d 1/2 at htoreal
  linarith

theorem normalized_factor_four (F : Set Point) (c d : Point)
    (hf : Convex ℝ F) (hfinite : volume F ≠ ∞)
    (ha : (0:Point) ∈ F) (hb : ex ∈ F) (hcF : c ∈ F) (hdF : d ∈ F)
    (hheight : c 1 < d 1)
    (hstrip : ∀ x ∈ F, x 0 ∈ Icc (0:ℝ) 1 ∧ x 1 ∈ Icc (c 1) (d 1)) :
    F ⊆ para (c-ex) ((2:ℝ) • ex) (d-c) ∧
      area (para (c-ex) ((2:ℝ) • ex) (d-c)) ≤ 4*area F := by
  have hc := (hstrip 0 ha).2.1
  have hd := (hstrip 0 ha).2.2
  refine ⟨strip_enclosure F c d (hstrip c hcF).1 (hstrip d hdF).1 hheight hstrip,?_⟩
  rw [strip_enclosure_area c d hheight.le]
  have hl := height_area_lower F c d hf hfinite ha hb hcF hdF hc hd
  linarith

theorem transport_factor_four (F : Set Point) (c d : Point)
    (L : Point →ₗ[ℝ] Point) (o : Point) (hL : LinearMap.det L ≠ 0)
    (h : F ⊆ para (c-ex) ((2:ℝ) • ex) (d-c) ∧
      area (para (c-ex) ((2:ℝ) • ex) (d-c)) ≤ 4*area F) :
    let a := o
    let b := o+L ex
    let C := o+L c
    let D := o+L d
    affineImage L o F ⊆ para (C-(b-a)) ((2:ℝ) • (b-a)) (D-C) ∧
      area (para (C-(b-a)) ((2:ℝ) • (b-a)) (D-C)) ≤ 4*area (affineImage L o F) := by
  dsimp
  have hp : affineImage L o (para (c-ex) ((2:ℝ) • ex) (d-c)) =
      para ((o+L c)-(o+L ex-o)) ((2:ℝ) • (o+L ex-o)) ((o+L d)-(o+L c)) := by
    rw [affine_para]
    simp [map_sub]
    congr 1 <;> try abel
  rw [← hp]
  refine ⟨?_, (common_area_ratio L o F _ 4 hL).2 h.2⟩
  rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
  exact ⟨L z,⟨z,h.1 hz,rfl⟩,rfl⟩

theorem lattice_diameter_parameters (a b c d : ℤ × ℤ) :
    para (latticePt c-(latticePt b-latticePt a))
      ((2:ℝ) • (latticePt b-latticePt a)) (latticePt d-latticePt c) =
    para (latticePt (c.1-(b.1-a.1),c.2-(b.2-a.2)))
      (latticePt (2*(b.1-a.1),2*(b.2-a.2)))
      (latticePt (d.1-c.1,d.2-c.2)) := by
  congr 1 <;> funext i <;> fin_cases i <;>
    simp [latticePt,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Int.cast_sub,Int.cast_mul]

def normal (e : Point) : Point := ![-e 1,e 0]

theorem diameter_chart_det (a b : Point) :
    det2 (b-a) (normal (b-a)) = sqdist a b := by
  simp [det2,normal,sqdist,Pi.sub_apply]
  ring

theorem diameter_chart_along (a b x : Point) :
    firstCoord a (b-a) (normal (b-a)) x = along a b x := by
  unfold firstCoord along
  rw [diameter_chart_det]
  congr 1
  simp [det2,normal,Pi.sub_apply]
  ring

theorem diameter_chart_recovers (a b x : Point) (h : 0 < sqdist a b)
    (ha : sqdist x a ≤ sqdist a b) (hb : sqdist x b ≤ sqdist a b) :
    ∃ p : Point, p 0 ∈ Icc (0:ℝ) 1 ∧
      x = a+sideMap (b-a) (normal (b-a)) p := by
  let u := b-a
  let v := normal u
  have hd : det2 u v ≠ 0 := by dsimp [u,v]; rw [diameter_chart_det]; exact h.ne'
  refine ⟨![firstCoord a u v x,secondCoord a u v x],?_,?_⟩
  · change firstCoord a u v x ∈ Icc (0:ℝ) 1
    dsimp [u,v]
    rw [diameter_chart_along]
    exact diameter_along a b x h ha hb
  · rw [sideMap_apply]
    simpa only [Matrix.cons_val_zero,Matrix.cons_val_one,add_assoc] using coordinates_recover a u v x hd

#print axioms diameter_along
#print axioms strip_enclosure
#print axioms strip_enclosure_area
#print axioms triangle_union
#print axioms zero_det_image_volume
#print axioms triangle_overlap_null
#print axioms basicTri_closed
#print axioms upperTri_closed
#print axioms upperTri_reflection
#print axioms basicTri_area
#print axioms triangle_area
#print axioms triangle_compact
#print axioms triangle_in_convex
#print axioms opposite_triangles_null
#print axioms height_area_lower
#print axioms normalized_factor_four
#print axioms transport_factor_four
#print axioms lattice_diameter_parameters
#print axioms diameter_chart_det
#print axioms diameter_chart_along
#print axioms diameter_chart_recovers

end
end SignalY.LatticeParallelogram
