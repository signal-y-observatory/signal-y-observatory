import WidthDeficitBalance
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
open Set Filter MeasureTheory
open scoped ENNReal Interval
namespace LocalDeficitCountermodel
open ReflectedAreaConvexity QuadrilateralEdgeStrip WidthDeficitBalance

/-- An actual convex polygon, not a sample of unrelated widths. -/
def K : Set P := {z | 0≤z.1 ∧ z.1≤3 ∧
  -(1+7*z.1)≤2*z.2 ∧ 2*z.2≤1+7*z.1 ∧
  -(9-z.1)≤2*z.2 ∧ 2*z.2≤9-z.1 ∧
  -(21-(19/3)*z.1)≤2*z.2 ∧ 2*z.2≤21-(19/3)*z.1}

theorem K_convex : Convex ℝ K := by
  intro u hu v hv a b ha hb hab
  rcases hu with ⟨u₁,u₂,u₃,u₄,u₅,u₆,u₇,u₈⟩
  rcases hv with ⟨v₁,v₂,v₃,v₄,v₅,v₆,v₇,v₈⟩
  change 0≤a*u.1+b*v.1 ∧ a*u.1+b*v.1≤3 ∧
    -(1+7*(a*u.1+b*v.1))≤2*(a*u.2+b*v.2) ∧ 2*(a*u.2+b*v.2)≤1+7*(a*u.1+b*v.1) ∧
    -(9-(a*u.1+b*v.1))≤2*(a*u.2+b*v.2) ∧ 2*(a*u.2+b*v.2)≤9-(a*u.1+b*v.1) ∧
    -(21-(19/3)*(a*u.1+b*v.1))≤2*(a*u.2+b*v.2) ∧ 2*(a*u.2+b*v.2)≤21-(19/3)*(a*u.1+b*v.1)
  refine ⟨add_nonneg (mul_nonneg ha u₁) (mul_nonneg hb v₁),?_,?_,?_,?_,?_,?_,?_⟩
  · nlinarith only [hab,mul_le_mul_of_nonneg_left u₂ ha,mul_le_mul_of_nonneg_left v₂ hb]
  · nlinarith only [hab,mul_le_mul_of_nonneg_left u₃ ha,mul_le_mul_of_nonneg_left v₃ hb]
  · nlinarith only [hab,mul_le_mul_of_nonneg_left u₄ ha,mul_le_mul_of_nonneg_left v₄ hb]
  · nlinarith only [hab,mul_le_mul_of_nonneg_left u₅ ha,mul_le_mul_of_nonneg_left v₅ hb]
  · nlinarith only [hab,mul_le_mul_of_nonneg_left u₆ ha,mul_le_mul_of_nonneg_left v₆ hb]
  · nlinarith only [hab,mul_le_mul_of_nonneg_left u₇ ha,mul_le_mul_of_nonneg_left v₇ hb]
  · nlinarith only [hab,mul_le_mul_of_nonneg_left u₈ ha,mul_le_mul_of_nonneg_left v₈ hb]

theorem K_closed : IsClosed K := by
  unfold K
  have h₁ : IsClosed {z : P | 0≤z.1} := isClosed_le continuous_const continuous_fst
  have h₂ : IsClosed {z : P | z.1≤3} := isClosed_le continuous_fst continuous_const
  have h₃ : IsClosed {z : P | -(1+7*z.1)≤2*z.2} := isClosed_le (by fun_prop) (by fun_prop)
  have h₄ : IsClosed {z : P | 2*z.2≤1+7*z.1} := isClosed_le (by fun_prop) (by fun_prop)
  have h₅ : IsClosed {z : P | -(9-z.1)≤2*z.2} := isClosed_le (by fun_prop) (by fun_prop)
  have h₆ : IsClosed {z : P | 2*z.2≤9-z.1} := isClosed_le (by fun_prop) (by fun_prop)
  have h₇ : IsClosed {z : P | -(21-(19/3)*z.1)≤2*z.2} := isClosed_le (by fun_prop) (by fun_prop)
  have h₈ : IsClosed {z : P | 2*z.2≤21-(19/3)*z.1} := isClosed_le (by fun_prop) (by fun_prop)
  exact h₁.inter (h₂.inter (h₃.inter (h₄.inter (h₅.inter (h₆.inter (h₇.inter h₈))))))

theorem K_strip (z : P) (hz : z∈K) : |z.2|≤4-|z.1-1|/2 := by
  rcases hz with ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩
  by_cases hx : z.1≤1
  · rw [abs_of_nonpos (sub_nonpos.mpr hx)]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hx))]
    exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem K_compact : IsCompact K := by
  apply (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (0:ℝ) 3 ×ˢ Icc (-4:ℝ) 4)).of_isClosed_subset K_closed
  intro z hz
  have e := abs_le.mp ((K_strip z hz).trans (by linarith [abs_nonneg (z.1-1)] : 4-|z.1-1|/2≤4))
  exact ⟨⟨hz.1,hz.2.1⟩,e⟩

theorem K_interior : (interior K).Nonempty := by
  refine ⟨(1,0),mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨1/4,by norm_num,?_⟩)⟩
  intro z hz
  rw [Metric.mem_ball,Prod.dist_eq] at hz
  have hx := (max_lt_iff.mp hz).1
  have hy := (max_lt_iff.mp hz).2
  change dist z.1 1<1/4 at hx
  change dist z.2 0<1/4 at hy
  rw [Real.dist_eq] at hx hy
  have hx' := abs_lt.mp hx
  have hy' := abs_lt.mp hy
  change 0≤z.1 ∧ z.1≤3 ∧ -(1+7*z.1)≤2*z.2 ∧ 2*z.2≤1+7*z.1 ∧
    -(9-z.1)≤2*z.2 ∧ 2*z.2≤9-z.1 ∧ -(21-(19/3)*z.1)≤2*z.2 ∧ 2*z.2≤21-(19/3)*z.1
  exact ⟨by linarith [hx'.1],by linarith [hx'.2],by linarith [hx'.1,hy'.1],
    by linarith [hx'.1,hy'.2],by linarith [hx'.2,hy'.1],by linarith [hx'.2,hy'.2],
    by linarith [hx'.2,hy'.1],by linarith [hx'.2,hy'.2]⟩

theorem K_near_face (y : ℝ) : (0,y)∈K ↔ -1/2≤y ∧ y≤1/2 := by
  unfold K; simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_,_,h₁,h₂,_,_,_,_⟩; exact ⟨by linarith,by linarith⟩
  · rintro ⟨h₁,h₂⟩
    refine ⟨by norm_num,by norm_num,by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩

theorem K_far_face (y : ℝ) : (3,y)∈K ↔ -1≤y ∧ y≤1 := by
  unfold K; simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_,_,_,_,_,_,h₁,h₂⟩; exact ⟨by linarith,by linarith⟩
  · rintro ⟨h₁,h₂⟩
    refine ⟨by norm_num,by norm_num,by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩

/-- The two original paired sites support every assigned slope,
including the endpoints of the full original edge. -/
theorem K_support_interval (t : ℝ) (ht : -1/2≤t) (ht' : t≤1/2) :
    (1,4)∈K ∧ (1,-4)∈K ∧
    ∀ z∈K, t-4≤z.2+t*z.1 ∧ z.2+t*z.1≤t+4 := by
  refine ⟨by norm_num [K],by norm_num [K],?_⟩
  intro z hz
  have h := K_strip z hz
  have htAbs : |t|≤1/2 := abs_le.mpr ⟨by linarith,ht'⟩
  have hbound : |z.2+t*(z.1-1)|≤4 := calc
    |z.2+t*(z.1-1)| ≤ |z.2|+|t*(z.1-1)| := abs_add_le _ _
    _ = |z.2|+|t| * |z.1-1| := by rw [abs_mul]
    _ ≤ (4-|z.1-1|/2)+(1/2)*|z.1-1| :=
      add_le_add h (mul_le_mul_of_nonneg_right htAbs (abs_nonneg _))
    _ = 4 := by ring
  exact ⟨by nlinarith only [(abs_le.mp hbound).1],by nlinarith only [(abs_le.mp hbound).2]⟩

def linearBand (S : Set ℝ) (c d : ℝ) : Set P :=
  {z | z.1∈S ∧ -(c+d*z.1)/2≤z.2 ∧ z.2≤(c+d*z.1)/2}

theorem linearBand_measurable (S : Set ℝ) (c d : ℝ) (hS : MeasurableSet S) :
    MeasurableSet (linearBand S c d) :=
  (continuous_fst.measurable hS).inter ((isClosed_le (by fun_prop) continuous_snd).measurableSet.inter
    ((isClosed_le continuous_snd (by fun_prop)).measurableSet))

theorem linearBand_volume (S : Set ℝ) (c d : ℝ) (hS : MeasurableSet S)
    (hi : IntegrableOn (fun x : ℝ=>c+d*x) S)
    (hn : ∀ x∈S,0≤c+d*x) :
    volume (linearBand S c d)=ENNReal.ofReal (∫ x in S,c+d*x) := by
  rw [Measure.volume_eq_prod,Measure.prod_apply (linearBand_measurable S c d hS)]
  have e : (fun x : ℝ=>volume (Prod.mk x ⁻¹' linearBand S c d))=
      S.indicator (fun x=>ENNReal.ofReal (c+d*x)) := by
    funext x
    by_cases hx : x∈S
    · rw [Set.indicator_of_mem hx]
      have he : Prod.mk x ⁻¹' linearBand S c d=Icc (-(c+d*x)/2) ((c+d*x)/2) := by
        ext y
        simp [linearBand,hx]
      rw [he,Real.volume_Icc]
      congr 1; ring
    · rw [Set.indicator_of_notMem hx]
      have he : Prod.mk x ⁻¹' linearBand S c d=∅ := by ext y; simp [linearBand,hx]
      rw [he,measure_empty]
  rw [e,lintegral_indicator hS]
  symm
  exact ofReal_integral_eq_lintegral_ofReal hi
    ((ae_restrict_mem hS).mono (fun x hx=>hn x hx))

theorem linearBand_ioc (a b c d : ℝ) (hab : a≤b)
    (hn : ∀ x∈Ioc a b,0≤c+d*x) :
    volume (linearBand (Ioc a b) c d)=ENNReal.ofReal (c*(b-a)+d*(b^2-a^2)/2) := by
  have h₁ : IntervalIntegrable (fun _ : ℝ=>c) volume a b := continuous_const.intervalIntegrable _ _
  have h₂ : IntervalIntegrable (fun x : ℝ=>d*x) volume a b := (by fun_prop : Continuous (fun x : ℝ=>d*x)).intervalIntegrable _ _
  rw [linearBand_volume _ _ _ measurableSet_Ioc (h₁.add h₂).1 hn,
    ← intervalIntegral.integral_of_le hab,intervalIntegral.integral_add h₁ h₂,
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,integral_id]
  congr 1; ring

theorem linearBand_ico (a b c d : ℝ) (hab : a≤b)
    (hn : ∀ x∈Ico a b,0≤c+d*x) (hn' : ∀ x∈Ioc a b,0≤c+d*x) :
    volume (linearBand (Ico a b) c d)=ENNReal.ofReal (c*(b-a)+d*(b^2-a^2)/2) := by
  have hi : IntegrableOn (fun x : ℝ=>c+d*x) (Ioc a b) :=
    ((by fun_prop : Continuous (fun x : ℝ=>c+d*x)).intervalIntegrable a b).1
  have hi' : IntegrableOn (fun x : ℝ=>c+d*x) (Ico a b) := by
    unfold IntegrableOn; rw [restrict_Ico_eq_restrict_Ioc]; exact hi
  rw [linearBand_volume _ _ _ measurableSet_Ico hi' hn,integral_Ico_eq_integral_Ioc,
    ← linearBand_volume _ _ _ measurableSet_Ioc hi hn',linearBand_ioc _ _ _ _ hab hn']

theorem K_left_tail : leftTail K 1=linearBand (Ico 0 1) 1 7 := by
  ext z
  change (z∈K ∧ z.1<1) ↔ (0≤z.1 ∧ z.1<1) ∧ -(1+7*z.1)/2≤z.2 ∧ z.2≤(1+7*z.1)/2
  constructor
  · rintro ⟨⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩,hx⟩
    exact ⟨⟨h₁,hx⟩,by linarith,by linarith⟩
  · rintro ⟨⟨h₁,hx⟩,h₃,h₄⟩
    exact ⟨⟨h₁,by linarith,by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩,hx⟩

theorem K_right_tail : rightTail K 1=
    linearBand (Ioc 1 (9/4)) 9 (-1) ∪ linearBand (Ioc (9/4) 3) 21 (-(19/3)) := by
  ext z
  change (z∈K ∧ 1<z.1) ↔
    ((1<z.1 ∧ z.1≤9/4) ∧ -(9+(-1)*z.1)/2≤z.2 ∧ z.2≤(9+(-1)*z.1)/2) ∨
    ((9/4<z.1 ∧ z.1≤3) ∧ -(21+(-(19/3))*z.1)/2≤z.2 ∧ z.2≤(21+(-(19/3))*z.1)/2)
  constructor
  · rintro ⟨⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩,hx⟩
    by_cases hz : z.1≤9/4
    · exact Or.inl ⟨⟨hx,hz⟩,by linarith,by linarith⟩
    · exact Or.inr ⟨⟨lt_of_not_ge hz,h₂⟩,by linarith,by linarith⟩
  · rintro (⟨⟨hx,hz⟩,hl,hu⟩|⟨⟨hx,hz⟩,hl,hu⟩)
    · exact ⟨⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩,hx⟩
    · exact ⟨⟨by linarith,hz,by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩,by linarith⟩

theorem K_tail_areas : volume (leftTail K 1)=ENNReal.ofReal (9/2) ∧
    volume (rightTail K 1)=ENNReal.ofReal (25/2) := by
  constructor
  · rw [K_left_tail,linearBand_ico _ _ _ _ (by norm_num) (fun x hx=>by linarith [hx.1])
      (fun x hx=>by linarith [hx.1])]
    norm_num
  · rw [K_right_tail]
    have hdis : Disjoint (linearBand (Ioc 1 (9/4)) 9 (-1)) (linearBand (Ioc (9/4) 3) 21 (-(19/3))) := by
      apply Set.disjoint_left.mpr
      intro z hz hz'
      exact (not_lt_of_ge hz.1.2) hz'.1.1
    rw [measure_union hdis (linearBand_measurable _ _ _ measurableSet_Ioc),
      linearBand_ioc _ _ _ _ (by norm_num) (fun x hx=>by linarith [hx.2]),
      linearBand_ioc _ _ _ _ (by norm_num) (fun x hx=>by linarith [hx.2]),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num

theorem K_equal_anchor_areas :
    (volume (hullAt K 0)).toReal=41 ∧ (volume (hullAt K (3,0))).toReal=41 := by
  have hp : ((1,4):P)∈K := by norm_num [K]
  have hq : ((1,-4):P)∈K := by norm_num [K]
  have hside (z : P) (hz : z∈K) : 0≤z.1 := hz.1
  have hcap (z : P) (hz : z∈K) : z.1≤3 := hz.2.1
  have hstrip (z : P) (hz : z∈K) : -4≤z.2 ∧ z.2≤4 :=
    abs_le.mp ((K_strip z hz).trans (by linarith [abs_nonneg (z.1-1)] : 4-|z.1-1|/2≤4))
  constructor
  · rw [zeroHull_real_area K K_compact K_convex 1 4 (by norm_num) (by norm_num) hp hq hside hstrip,
      K_tail_areas.2,ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  · rw [far_anchor_real_area K K_compact K_convex 3 1 4 (by norm_num) (by norm_num) (by norm_num) hp hq hside hcap hstrip,
      K_tail_areas.1,ENNReal.toReal_ofReal (by norm_num)]
    norm_num

theorem K_not_centrally_symmetric :
    ¬∃ m : P, ∀ z∈K,(2:ℝ) • m-z∈K := by
  rintro ⟨m,hm⟩
  have hA : ((0,0):P)∈K := (K_near_face 0).mpr ⟨by norm_num,by norm_num⟩
  have hB : ((3,0):P)∈K := (K_far_face 0).mpr ⟨by norm_num,by norm_num⟩
  have hA' := (hm (0,0) hA).2.1
  have hB' := (hm (3,0) hB).1
  change 2*m.1-0≤3 at hA'
  change 0≤2*m.1-3 at hB'
  have hx : 2*m.1=3 := by linarith
  have hU : ((3,1):P)∈K := (K_far_face 1).mpr ⟨by norm_num,by norm_num⟩
  have hL : ((3,-1):P)∈K := (K_far_face (-1)).mpr ⟨by norm_num,by norm_num⟩
  have hU' := hm (3,1) hU
  have hL' := hm (3,-1) hL
  change (2*m.1-3,2*m.2-1)∈K at hU'
  change (2*m.1-3,2*m.2-(-1))∈K at hL'
  rw [hx,sub_self] at hU' hL'
  have e₁ := (K_near_face _).mp hU'
  have e₂ := (K_near_face _).mp hL'
  linarith [e₁.1,e₂.2]

/-- In fact every anchor of both corresponding straight faces
has the same actual reflected-hull area. The countermodel does not
merely pass a two-point sample: it passes the complete local edge
constancy and support interval, but is not centrally symmetric. -/
theorem K_entire_parallel_edges_equal_area (t : ℝ) (ht : -1/2≤t) (ht' : t≤1/2) :
    (volume (hullAt K (0,t))).toReal=41 ∧ (volume (hullAt K (3,-2*t))).toReal=41 := by
  let u : P := (1,-t)
  let v : P := (0,1)
  have hd : u.1*v.2-u.2*v.1≠0 := by norm_num [u,v]
  let f := diagonalPlacement (0,t) u v hd
  have hf (z : P) : f z=(z.1,t-t*z.1+z.2) := by
    unfold f; rw [diagonalPlacement_formula]
    apply Prod.ext <;> simp [u,v,smul_eq_mul,sub_eq_add_neg,mul_comm]
  have hMP : MeasurePreserving (f : P→P) volume volume := by
    have e : (f:P→P)=fun z : P=>(id z.1,t-t*z.1+z.2) := funext hf
    rw [e,Measure.volume_eq_prod]
    exact (MeasurePreserving.id (volume : Measure ℝ)).skew_product
      (g := fun x y : ℝ=>t-t*x+y) (by fun_prop)
      (Filter.Eventually.of_forall (fun x=>(measurePreserving_add_left volume (t-t*x)).map_eq))
  let D := f.symm '' K
  have hDc : IsCompact D := K_compact.image (affine_continuous f.symm)
  have hDv : Convex ℝ D := K_convex.affine_image f.symm.toAffineMap
  have hmem (z : P) : z∈D ↔ f z∈K := by
    constructor
    · rintro ⟨y,hy,rfl⟩; simpa using hy
    · intro hz; exact ⟨f z,hz,f.symm_apply_apply z⟩
  obtain ⟨hp,hq,hbounds⟩ := K_support_interval t ht ht'
  have hpD : (1,4)∈D := by
    apply (hmem _).mpr
    rw [hf]; simpa using hp
  have hqD : (1,-4)∈D := by
    apply (hmem _).mpr
    rw [hf]; simpa using hq
  have hside (z : P) (hz : z∈D) : 0≤z.1 := by
    have h := ((hmem z).mp hz).1; rwa [hf] at h
  have hcap (z : P) (hz : z∈D) : z.1≤3 := by
    have h := ((hmem z).mp hz).2.1; rwa [hf] at h
  have hstrip (z : P) (hz : z∈D) : -4≤z.2 ∧ z.2≤4 := by
    have h := hbounds (f z) ((hmem z).mp hz)
    rw [hf] at h
    change t-4≤t-t*z.1+z.2+t*z.1 ∧ t-t*z.1+z.2+t*z.1≤t+4 at h
    exact ⟨by linarith [h.1],by linarith [h.2]⟩
  have hL : leftTail D 1=f ⁻¹' leftTail K 1 := by
    ext z; change (z∈D ∧ z.1<1) ↔ (f z∈K ∧ (f z).1<1); rw [hmem,hf]
  have hT : rightTail D 1=f ⁻¹' rightTail K 1 := by
    ext z; change (z∈D ∧ 1<z.1) ↔ (f z∈K ∧ 1<(f z).1); rw [hmem,hf]
  have hLm : MeasurableSet (leftTail K 1) := K_closed.measurableSet.inter (continuous_fst.measurable measurableSet_Iio)
  have hTm := rightTail_measurable K K_compact 1
  have hLvol : volume (leftTail D 1)=ENNReal.ofReal (9/2) := by
    rw [hL,hMP.measure_preimage hLm.nullMeasurableSet,K_tail_areas.1]
  have hTvol : volume (rightTail D 1)=ENNReal.ofReal (25/2) := by
    rw [hT,hMP.measure_preimage hTm.nullMeasurableSet,K_tail_areas.2]
  have hDK : f '' D=K := by unfold D; rw [image_image]; simp
  have htransport (z : P) : volume (hullAt D z)=volume (hullAt K (f z)) := by
    have he := affine_hullAt f D z
    rw [hDK] at he
    have hpre : hullAt D z=f ⁻¹' hullAt K (f z) := by
      rw [← he]; ext x; constructor
      · exact fun hx=>⟨x,hx,rfl⟩
      · rintro ⟨w,hw,hew⟩; exact f.injective hew ▸ hw
    have hKmeas : MeasurableSet (hullAt K (f z)) := by
      have e : reflectedHull K (f z) 0=hullAt K (f z) := by
        simp [reflectedHull,horizontalAnchor,hullAt]
      rw [← e,← exact_reflected_shadow]
      exact (shadow_compact _ (liftedReflection_compact K _ K_compact K_convex ⟨_,hp⟩) _).isClosed.measurableSet
    rw [hpre]
    exact hMP.measure_preimage hKmeas.nullMeasurableSet
  constructor
  · have e := zeroHull_real_area D hDc hDv 1 4 (by norm_num) (by norm_num) hpD hqD hside hstrip
    rw [htransport,hf,hTvol,ENNReal.toReal_ofReal (by norm_num)] at e
    norm_num at e
    exact e
  · have e := far_anchor_real_area D hDc hDv 3 1 4 (by norm_num) (by norm_num) (by norm_num) hpD hqD hside hcap hstrip
    rw [htransport,hf,hLvol,ENNReal.toReal_ofReal (by norm_num)] at e
    have he : ((3,t-t*3+0):P)=(3,-2*t) := by apply Prod.ext <;> ring
    rw [he] at e
    norm_num at e
    simpa only [neg_mul] using e

#print axioms K_convex
#print axioms K_compact
#print axioms K_interior
#print axioms K_near_face
#print axioms K_far_face
#print axioms K_support_interval
#print axioms linearBand_volume
#print axioms linearBand_ioc
#print axioms linearBand_ico
#print axioms K_left_tail
#print axioms K_right_tail
#print axioms K_tail_areas
#print axioms K_equal_anchor_areas
#print axioms K_not_centrally_symmetric
#print axioms K_entire_parallel_edges_equal_area
end LocalDeficitCountermodel
