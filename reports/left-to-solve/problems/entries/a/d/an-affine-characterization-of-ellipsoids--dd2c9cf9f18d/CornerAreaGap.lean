import LocalDeficitCountermodel
open Set MeasureTheory
open scoped ENNReal Interval
namespace CornerAreaGap
open ReflectedAreaConvexity QuadrilateralEdgeStrip WidthDeficitBalance LocalDeficitCountermodel

def H : Set P := hullAt K (1,4)
def reflect (z : P) : P := (2-z.1,8-z.2)
theorem H_convex : Convex ℝ H := convex_convexHull ℝ _
theorem H_original (z : P) (hz : z∈K) : z∈H :=
  subset_convexHull ℝ _ (Or.inl hz)
theorem H_reflected (z : P) (hz : z∈K) : reflect z∈H := by
  apply subset_convexHull ℝ _
  right
  refine ⟨z,hz,?_⟩
  apply Prod.ext <;> norm_num [reflect,smul_eq_mul]

theorem H_compact : IsCompact H := by
  have e : reflectedHull K (1,4) 0=H := by simp [H,reflectedHull,horizontalAnchor,hullAt]
  rw [← e,← exact_reflected_shadow]
  exact shadow_compact _ (liftedReflection_compact K _ K_compact K_convex ⟨(1,4),by norm_num [K]⟩) _

/-- The exact five lower-chain vertices and their reflected partners. -/
theorem corners : ((-1,7):P)∈H ∧ ((0,-1/2):P)∈H ∧ ((1,-4):P)∈H ∧
    ((9/4,-27/8):P)∈H ∧ ((3,-1):P)∈H ∧
    ((1,12):P)∈H ∧ ((2,17/2):P)∈H ∧ ((3,1):P)∈H := by
  refine ⟨?_,H_original _ (by norm_num [K]),H_original _ (by norm_num [K]),
    H_original _ (by norm_num [K]),H_original _ (by norm_num [K]),?_,?_,H_original _ (by norm_num [K])⟩
  · have e := H_reflected (3,1) (by norm_num [K])
    norm_num [reflect] at e; exact e
  · have e := H_reflected (1,-4) (by norm_num [K])
    norm_num [reflect] at e; exact e
  · have e := H_reflected (0,-1/2) (by norm_num [K])
    norm_num [reflect] at e; exact e

theorem affine_segment (a b c d x : ℝ) (hab : a<b) (hax : a≤x) (hxb : x≤b)
    (ha : (a,c+d*a)∈H) (hb : (b,c+d*b)∈H) : (x,c+d*x)∈H := by
  let t := (x-a)/(b-a)
  have ht : 0≤t := div_nonneg (sub_nonneg.mpr hax) (sub_pos.mpr hab).le
  have ht' : t≤1 := (div_le_one (sub_pos.mpr hab)).mpr (by linarith)
  have hmul : t*(b-a)=x-a := div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr hab))
  have hx : t*b+(1-t)*a=x := by nlinarith only [hmul]
  have h := H_convex hb ha ht (sub_nonneg.mpr ht') (show t+(1-t)=1 by ring)
  have e : t • ((b,c+d*b):P)+(1-t) • ((a,c+d*a):P)=(x,c+d*x) := by
    apply Prod.ext
    · exact hx
    · change t*(c+d*b)+(1-t)*(c+d*a)=c+d*x
      linear_combination d*hx
  rwa [e] at h

def band (S : Set ℝ) (l m u n : ℝ) : Set P :=
  {z | z.1∈S ∧ l+m*z.1≤z.2 ∧ z.2≤u+n*z.1}

theorem band_measurable (S : Set ℝ) (l m u n : ℝ) (hS : MeasurableSet S) :
    MeasurableSet (band S l m u n) :=
  (continuous_fst.measurable hS).inter ((isClosed_le (by fun_prop) continuous_snd).measurableSet.inter
    ((isClosed_le continuous_snd (by fun_prop)).measurableSet))

theorem band_volume (S : Set ℝ) (l m u n : ℝ) (hS : MeasurableSet S)
    (hi : IntegrableOn (fun x : ℝ=>(u-l)+(n-m)*x) S)
    (hn : ∀ x∈S,0≤(u-l)+(n-m)*x) :
    volume (band S l m u n)=ENNReal.ofReal (∫ x in S,(u-l)+(n-m)*x) := by
  rw [Measure.volume_eq_prod,Measure.prod_apply (band_measurable S l m u n hS)]
  have e : (fun x : ℝ=>volume (Prod.mk x ⁻¹' band S l m u n))=
      S.indicator (fun x=>ENNReal.ofReal ((u-l)+(n-m)*x)) := by
    funext x
    by_cases hx : x∈S
    · rw [Set.indicator_of_mem hx]
      have he : Prod.mk x ⁻¹' band S l m u n=Icc (l+m*x) (u+n*x) := by
        ext y; simp [band,hx]
      rw [he,Real.volume_Icc]
      congr 1; ring
    · rw [Set.indicator_of_notMem hx]
      have he : Prod.mk x ⁻¹' band S l m u n=∅ := by ext y; simp [band,hx]
      rw [he,measure_empty]
  rw [e,lintegral_indicator hS]
  symm
  exact ofReal_integral_eq_lintegral_ofReal hi
    ((ae_restrict_mem hS).mono (fun x hx=>hn x hx))

theorem band_ioc (a b l m u n : ℝ) (hab : a≤b)
    (hn : ∀ x∈Ioc a b,0≤(u-l)+(n-m)*x) :
    volume (band (Ioc a b) l m u n)=ENNReal.ofReal ((u-l)*(b-a)+(n-m)*(b^2-a^2)/2) := by
  have h₁ : IntervalIntegrable (fun _ : ℝ=>u-l) volume a b := continuous_const.intervalIntegrable _ _
  have h₂ : IntervalIntegrable (fun x : ℝ=>(n-m)*x) volume a b := (by fun_prop : Continuous (fun x : ℝ=>(n-m)*x)).intervalIntegrable _ _
  rw [band_volume _ _ _ _ _ measurableSet_Ioc (h₁.add h₂).1 hn,
    ← intervalIntegral.integral_of_le hab,intervalIntegral.integral_add h₁ h₂,
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,integral_id]
  congr 1; ring

def B₁ := band (Ioc 1 2) (-9/2) (1/2) (31/2) (-7/2)
def B₂ := band (Ioc 2 (9/4)) (-9/2) (1/2) (47/2) (-15/2)
def B₃ := band (Ioc (9/4) 3) (-21/2) (19/6) (47/2) (-15/2)
def T := B₁ ∪ B₂ ∪ B₃

theorem lower1 (x : ℝ) (h : 1≤x) (h' : x≤9/4) : (x,-9/2+1/2*x)∈H := by
  apply affine_segment 1 (9/4) _ _ x (by norm_num) h h'
  · norm_num; exact corners.2.2.1
  · norm_num; convert corners.2.2.2.1 using 1; norm_num
theorem lower2 (x : ℝ) (h : 9/4≤x) (h' : x≤3) : (x,-21/2+19/6*x)∈H := by
  apply affine_segment (9/4) 3 _ _ x (by norm_num) h h'
  · norm_num; convert corners.2.2.2.1 using 1; norm_num
  · norm_num; exact corners.2.2.2.2.1
theorem upper1 (x : ℝ) (h : 1≤x) (h' : x≤2) : (x,31/2+(-7/2)*x)∈H := by
  exact affine_segment 1 2 (31/2) (-7/2) x (by norm_num) h h' (by norm_num; exact corners.2.2.2.2.2.1) (by norm_num; exact corners.2.2.2.2.2.2.1)
theorem upper2 (x : ℝ) (h : 2≤x) (h' : x≤3) : (x,47/2+(-15/2)*x)∈H := by
  exact affine_segment 2 3 (47/2) (-15/2) x (by norm_num) h h' (by norm_num; exact corners.2.2.2.2.2.2.1) (by norm_num; exact corners.2.2.2.2.2.2.2)

theorem T_subset : T⊆H := by
  rintro ⟨x,y⟩ ((h|h)|h)
  · rcases h with ⟨⟨hx,hx'⟩,hl,hu⟩
    apply vertical_segment_mem H H_convex x _ _ y (lower1 x hx.le (by linarith)) (upper1 x hx.le hx')
    · exact hl
    · exact hu
  · rcases h with ⟨⟨hx,hx'⟩,hl,hu⟩
    apply vertical_segment_mem H H_convex x _ _ y (lower1 x (by linarith) hx') (upper2 x hx.le (by linarith))
    · exact hl
    · exact hu
  · rcases h with ⟨⟨hx,hx'⟩,hl,hu⟩
    apply vertical_segment_mem H H_convex x _ _ y (lower2 x hx.le hx') (upper2 x (by linarith) hx')
    · exact hl
    · exact hu

theorem T_measurable : MeasurableSet T :=
  ((band_measurable _ _ _ _ _ measurableSet_Ioc).union (band_measurable _ _ _ _ _ measurableSet_Ioc)).union
    (band_measurable _ _ _ _ _ measurableSet_Ioc)
theorem T_right (z : P) (h : z∈T) : 1<z.1 := by
  rcases h with (h|h)|h
  · exact h.1.1
  · linarith [h.1.1]
  · linarith [h.1.1]
theorem T_volume : volume T=ENNReal.ofReal (85/4) := by
  have hd₁ : Disjoint B₁ B₂ := Set.disjoint_left.mpr (fun z h k=>not_lt_of_ge h.1.2 k.1.1)
  have hd₂ : Disjoint (B₁∪B₂) B₃ := Set.disjoint_left.mpr (fun z h k=>by
    rcases h with h|h
    · linarith [h.1.2,k.1.1]
    · exact not_lt_of_ge h.1.2 k.1.1)
  unfold T
  rw [measure_union hd₂ (band_measurable _ _ _ _ _ measurableSet_Ioc),
    measure_union hd₁ (band_measurable _ _ _ _ _ measurableSet_Ioc)]
  unfold B₁ B₂ B₃
  rw [band_ioc _ _ _ _ _ _ (by norm_num) (fun x h=>by linarith [h.2]),
    band_ioc _ _ _ _ _ _ (by norm_num) (fun x h=>by linarith [h.2]),
    band_ioc _ _ _ _ _ _ (by norm_num) (fun x h=>by linarith [h.2]),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

theorem reflect_involutive (z : P) : reflect (reflect z)=z := by
  apply Prod.ext <;> simp [reflect]
theorem reflect_preserves_volume : MeasurePreserving reflect volume volume := by
  have e : reflect=Prod.map (fun x : ℝ=>2-x) (fun y : ℝ=>8-y) := by rfl
  rw [e,Measure.volume_eq_prod]
  exact (volume.measurePreserving_sub_left 2).prod (volume.measurePreserving_sub_left 8)
theorem H_reflect_mem (z : P) (hz : z∈H) : reflect z∈H := by
  let f := diagonalPlacement (2,8) (-1,0) (0,-1) (by norm_num)
  have hF (w : P) : f w=reflect w := by
    unfold f; rw [diagonalPlacement_formula]
    apply Prod.ext <;> norm_num [reflect,smul_eq_mul] <;> ring
  have hf : f.toAffineMap '' H ⊆ H := by
    change f.toAffineMap '' convexHull ℝ _ ⊆ H
    rw [AffineMap.image_convexHull]
    apply convexHull_min
    · rintro _ ⟨w,hw,rfl⟩
      change f w∈H
      rw [hF]
      rcases hw with hw|⟨u,hu,rfl⟩
      · exact H_reflected _ hw
      · have e : reflect ((2:ℝ) • (1,4)-u)=u := by
          apply Prod.ext <;> norm_num [reflect,smul_eq_mul]
        rw [e]; exact H_original _ hu
    · exact H_convex
  rw [← hF]
  exact hf ⟨z,hz,rfl⟩

theorem corner_area_lower : (volume H).toReal≥85/2 := by
  let U := reflect ⁻¹' T
  have hUm : MeasurableSet U := reflect_preserves_volume.measurable T_measurable
  have hUd : Disjoint T U := Set.disjoint_left.mpr (fun z hz hu=>by
    have a := T_right z hz
    have b := T_right (reflect z) hu
    change 1<2-z.1 at b
    linarith)
  have hUs : U⊆H := by
    intro z hz
    have h := H_reflect_mem (reflect z) (T_subset hz)
    rwa [reflect_involutive] at h
  have hUv : volume U=volume T := reflect_preserves_volume.measure_preimage T_measurable.nullMeasurableSet
  have hvol : volume (T∪U)=ENNReal.ofReal (85/2) := by
    rw [measure_union hUd hUm,hUv,T_volume,← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hle : volume (T∪U)≤volume H := measure_mono (union_subset T_subset hUs)
  rw [hvol] at hle
  have e := ENNReal.toReal_mono (ne_of_lt H_compact.measure_lt_top) hle
  simpa [ENNReal.toReal_ofReal (by norm_num : 0≤(85/2:ℝ))] using e

theorem corner_boundary : ((1,4):P)∈frontier K := by
  rw [frontier, K_closed.closure_eq]
  refine ⟨by norm_num [K],?_⟩
  intro h
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h)
  have hm : ((1,4+r/2):P)∈Metric.ball (1,4) r := by
    rw [Metric.mem_ball,Prod.dist_eq]
    simp only [Real.dist_eq,sub_self,abs_zero]
    have e : 4+r/2-4=r/2 := by ring
    rw [e,abs_of_pos (by positivity)]
    exact max_lt hr (by linarith)
  have hs := K_strip _ (hball hm)
  have hk := (abs_le.mp hs).2
  change 4+r/2≤4-|1-1|/2 at hk
  norm_num at hk
  linarith

theorem corner_area_gap : (volume H).toReal>41 := by linarith [corner_area_lower]

#print axioms corners
#print axioms affine_segment
#print axioms band_volume
#print axioms band_ioc
#print axioms T_subset
#print axioms T_volume
#print axioms H_reflect_mem
#print axioms corner_area_lower
#print axioms corner_boundary
#print axioms corner_area_gap
end CornerAreaGap
