import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.Join
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Module

open Set MeasureTheory
open scoped ENNReal Pointwise

namespace ReflectedAreaConvexity
abbrev P := ℝ × ℝ
abbrev Lift := ℝ × P

/-- A lifted point retains its transverse height, its initial
longitudinal coordinate and its longitudinal velocity. -/
def read (t : ℝ) : Lift →ₗ[ℝ] P where
  toFun p := (p.1,p.2.1+t*p.2.2)
  map_add' a b := by apply Prod.ext <;> simp; ring
  map_smul' c p := by apply Prod.ext <;> simp; ring

def longitudinal (t : ℝ) : P →ₗ[ℝ] ℝ where
  toFun p := p.1+t*p.2
  map_add' a b := by simp; ring
  map_smul' c p := by simp; ring

def shadow (S : Set Lift) (t : ℝ) : Set P := read t '' S
def fiber (S : Set Lift) (y : ℝ) : Set P := (fun p => (y,p)) ⁻¹' S
def slice (S : Set Lift) (t y : ℝ) : Set ℝ := (Prod.mk y) ⁻¹' shadow S t

/-- The exact same lifted fiber gives every longitudinal reading.
Changing time does not change the transverse membership witness. -/
theorem exact_slice (S : Set Lift) (t y : ℝ) :
    slice S t y = longitudinal t '' fiber S y := by
  ext z; constructor
  · rintro ⟨⟨h,p⟩,hp,he⟩
    have hh : h=y := congrArg Prod.fst he
    subst h
    exact ⟨p,hp,congrArg Prod.snd he⟩
  · rintro ⟨p,hp,rfl⟩
    exact ⟨(y,p),hp,rfl⟩

theorem read_continuous (t : ℝ) : Continuous (read t) := by
  change Continuous (fun p : Lift => (p.1,p.2.1+t*p.2.2))
  fun_prop

theorem longitudinal_continuous (t : ℝ) : Continuous (longitudinal t) := by
  change Continuous (fun p : P => p.1+t*p.2)
  fun_prop

theorem shadow_compact (S : Set Lift) (hS : IsCompact S) (t : ℝ) :
    IsCompact (shadow S t) := hS.image (read_continuous t)

theorem shadow_convex (S : Set Lift) (hS : Convex ℝ S) (t : ℝ) :
    Convex ℝ (shadow S t) := hS.linear_image (read t)

theorem fiber_compact (S : Set Lift) (hS : IsCompact S) (y : ℝ) :
    IsCompact (fiber S y) := by
  apply (hS.image continuous_snd).of_isClosed_subset
  · exact hS.isClosed.preimage (by fun_prop)
  · intro p hp
    exact ⟨(y,p),hp,rfl⟩

theorem fiber_convex (S : Set Lift) (hS : Convex ℝ S) (y : ℝ) :
    Convex ℝ (fiber S y) := by
  intro a ha b hb u v hu hv huv
  have hc := hS ha hb hu hv huv
  change (y,u • a+v • b) ∈ S
  convert hc using 1
  apply Prod.ext
  · simp [smul_eq_mul]
    linear_combination -y*huv
  · rfl

theorem slice_compact (S : Set Lift) (hS : IsCompact S) (t y : ℝ) :
    IsCompact (slice S t y) := by
  rw [exact_slice]
  exact (fiber_compact S hS y).image (longitudinal_continuous t)

theorem slice_convex (S : Set Lift) (hS : Convex ℝ S) (t y : ℝ) :
    Convex ℝ (slice S t y) := by
  rw [exact_slice]
  exact (fiber_convex S hS y).linear_image (longitudinal t)

theorem longitudinal_affine (p : P) (s t α β : ℝ) (h : α+β=1) :
    longitudinal (α*s+β*t) p = α*longitudinal s p+β*longitudinal t p := by
  change p.1+(α*s+β*t)*p.2=α*(p.1+s*p.2)+β*(p.1+t*p.2)
  linear_combination -p.1*h

/-- A compact convex real slice is an exact closed interval, even
when it is a singleton. -/
theorem compact_interval (T : Set ℝ) (hc : IsCompact T) (hv : Convex ℝ T)
    (hn : T.Nonempty) : ∃ l r, l≤r ∧ T=Icc l r := by
  have hl := hc.sInf_mem hn
  have hr := hc.sSup_mem hn
  have hL (x : ℝ) (hx : x∈T) : sInf T≤x := csInf_le hc.bddBelow hx
  have hR (x : ℝ) (hx : x∈T) : x≤sSup T := le_csSup hc.bddAbove hx
  refine ⟨sInf T,sSup T,hL _ hr,Subset.antisymm ?_ ?_⟩
  · exact fun x hx => ⟨hL x hx,hR x hx⟩
  · rw [← segment_eq_Icc (hL _ hr)]
    exact hv.segment_subset hl hr

/-- At fixed height the admissible lifted witnesses are unchanged.
An intermediate longitudinal interval is contained in the interval
formed by the weighted endpoint extrema at the two original times. -/
theorem slice_measure_convex (S : Set Lift) (hc : IsCompact S) (hv : Convex ℝ S)
    (s t α β y : ℝ) (ha : 0≤α) (hb : 0≤β) (hab : α+β=1) :
    volume (slice S (α*s+β*t) y) ≤
      ENNReal.ofReal α * volume (slice S s y)+
      ENNReal.ofReal β * volume (slice S t y) := by
  by_cases hn : (fiber S y).Nonempty
  · have hns : (slice S s y).Nonempty := by rw [exact_slice]; exact hn.image _
    have hnt : (slice S t y).Nonempty := by rw [exact_slice]; exact hn.image _
    obtain ⟨ls,us,hls,hes⟩ := compact_interval _ (slice_compact S hc s y) (slice_convex S hv s y) hns
    obtain ⟨lt,ut,hlt,het⟩ := compact_interval _ (slice_compact S hc t y) (slice_convex S hv t y) hnt
    have hsub : slice S (α*s+β*t) y ⊆ Icc (α*ls+β*lt) (α*us+β*ut) := by
      rw [exact_slice]
      rintro z ⟨p,hp,rfl⟩
      have hs' : longitudinal s p ∈ slice S s y := by rw [exact_slice]; exact ⟨p,hp,rfl⟩
      have ht' : longitudinal t p ∈ slice S t y := by rw [exact_slice]; exact ⟨p,hp,rfl⟩
      rw [hes] at hs'; rw [het] at ht'
      obtain ⟨hs1,hs2⟩ := hs'; obtain ⟨ht1,ht2⟩ := ht'
      rw [longitudinal_affine p s t α β hab]
      exact ⟨add_le_add (mul_le_mul_of_nonneg_left hs1 ha) (mul_le_mul_of_nonneg_left ht1 hb),
        add_le_add (mul_le_mul_of_nonneg_left hs2 ha) (mul_le_mul_of_nonneg_left ht2 hb)⟩
    calc
      volume (slice S (α*s+β*t) y) ≤ volume (Icc (α*ls+β*lt) (α*us+β*ut)) := measure_mono hsub
      _ = ENNReal.ofReal α*volume (slice S s y)+ENNReal.ofReal β*volume (slice S t y) := by
        rw [hes,het,Real.volume_Icc,Real.volume_Icc,Real.volume_Icc,
          ← ENNReal.ofReal_mul ha,← ENNReal.ofReal_mul hb,
          ← ENNReal.ofReal_add (mul_nonneg ha (sub_nonneg.mpr hls)) (mul_nonneg hb (sub_nonneg.mpr hlt))]
        congr 1
        ring
  · have he : fiber S y=∅ := Set.not_nonempty_iff_eq_empty.mp hn
    rw [exact_slice,exact_slice,exact_slice,he,image_empty]
    simp

/-- Lebesgue area is the integral of actual transverse slice
lengths. No count of changing hull vertices is involved. -/
theorem shadow_fubini (S : Set Lift) (hc : IsCompact S) (t : ℝ) :
    volume (shadow S t) = ∫⁻ y : ℝ, volume (slice S t y) := by
  exact Measure.prod_apply (shadow_compact S hc t).isClosed.measurableSet

theorem slice_measurable (S : Set Lift) (hc : IsCompact S) (t : ℝ) :
    Measurable (fun y : ℝ => volume (slice S t y)) := by
  exact measurable_measure_prodMk_left (shadow_compact S hc t).isClosed.measurableSet

theorem shadow_volume_convex (S : Set Lift) (hc : IsCompact S) (hv : Convex ℝ S)
    (s t α β : ℝ) (ha : 0≤α) (hb : 0≤β) (hab : α+β=1) :
    volume (shadow S (α*s+β*t)) ≤
      ENNReal.ofReal α * volume (shadow S s)+ENNReal.ofReal β * volume (shadow S t) := by
  rw [shadow_fubini S hc,shadow_fubini S hc,shadow_fubini S hc]
  calc
    (∫⁻ y : ℝ, volume (slice S (α*s+β*t) y)) ≤
      ∫⁻ y : ℝ, ENNReal.ofReal α * volume (slice S s y)+
        ENNReal.ofReal β * volume (slice S t y) :=
          lintegral_mono (fun y => slice_measure_convex S hc hv s t α β y ha hb hab)
    _ = ENNReal.ofReal α * (∫⁻ y : ℝ, volume (slice S s y))+
        ENNReal.ofReal β * (∫⁻ y : ℝ, volume (slice S t y)) := by
      rw [lintegral_add_left ((slice_measurable S hc s).const_mul _),
        lintegral_const_mul _ (slice_measurable S hc s),
        lintegral_const_mul _ (slice_measurable S hc t)]

theorem shadow_area_convex (S : Set Lift) (hc : IsCompact S) (hv : Convex ℝ S) :
    ConvexOn ℝ univ (fun t => (volume (shadow S t)).toReal) := by
  refine ⟨convex_univ,?_⟩
  intro s _ t _ α β ha hb hab
  change (volume (shadow S (α*s+β*t))).toReal ≤
    α*(volume (shadow S s)).toReal+β*(volume (shadow S t)).toReal
  have hs : volume (shadow S s)≠⊤ := (shadow_compact S hc s).measure_lt_top.ne
  have ht : volume (shadow S t)≠⊤ := (shadow_compact S hc t).measure_lt_top.ne
  have hfinite : ENNReal.ofReal α * volume (shadow S s)+ENNReal.ofReal β * volume (shadow S t)≠⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hs,ENNReal.mul_ne_top ENNReal.ofReal_ne_top ht⟩
  have hh := ENNReal.toReal_mono hfinite (shadow_volume_convex S hc hv s t α β ha hb hab)
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hs) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ht),
    ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal ha,ENNReal.toReal_ofReal hb] at hh
  exact hh

/-- For a convex scalar function, equality at the endpoints and
their midpoint forces equality throughout the interval. -/
theorem endpoint_midpoint_constancy (f : ℝ → ℝ) (hf : ConvexOn ℝ univ f) (C : ℝ) :
    (f 0=C ∧ f (1/2)=C ∧ f 1=C) ↔ ∀ t, 0≤t → t≤1 → f t=C := by
  constructor
  · rintro ⟨h0,hm,h1⟩ t ht0 ht1
    have upper := hf.2 (mem_univ (0:ℝ)) (mem_univ (1:ℝ))
      (sub_nonneg.mpr ht1) ht0 (show (1-t)+t=1 by ring)
    simp [smul_eq_mul,h0,h1] at upper
    have hu : f t≤C := by linarith
    apply le_antisymm hu
    by_cases h : t≤1/2
    · let r : ℝ := 1/(2*(1-t))
      have hd : 0<1-t := by linarith
      have hr : 0<r := div_pos (by norm_num) (mul_pos (by norm_num) hd)
      have hr1 : r≤1 := (div_le_iff₀ (mul_pos (by norm_num) hd)).2 (by linarith)
      have he : r*t+(1-r)*1=1/2 := by
        dsimp [r]
        field_simp
        ring
      have H := hf.2 (mem_univ t) (mem_univ (1:ℝ)) hr.le (sub_nonneg.mpr hr1)
        (show r+(1-r)=1 by ring)
      change f (r*t+(1-r)*1) ≤ r*f t+(1-r)*f 1 at H
      rw [he,hm,h1] at H
      by_contra! hn
      exact (not_lt_of_ge H) (by nlinarith [mul_pos hr (sub_pos.mpr hn)])
    · let r : ℝ := 1/(2*t)
      have hd : 0<t := by linarith
      have hr : 0<r := div_pos (by norm_num) (mul_pos (by norm_num) hd)
      have hr1 : r≤1 := (div_le_iff₀ (mul_pos (by norm_num) hd)).2 (by linarith)
      have he : r*t+(1-r)*0=1/2 := by
        dsimp [r]
        field_simp
        ring
      have H := hf.2 (mem_univ t) (mem_univ (0:ℝ)) hr.le (sub_nonneg.mpr hr1)
        (show r+(1-r)=1 by ring)
      change f (r*t+(1-r)*0) ≤ r*f t+(1-r)*f 0 at H
      rw [he,hm,h0] at H
      by_contra! hn
      exact (not_lt_of_ge H) (by nlinarith [mul_pos hr (sub_pos.mpr hn)])
  · intro h
    exact ⟨h 0 (by norm_num) (by norm_num),h _ (by norm_num) (by norm_num),h 1 (by norm_num) (by norm_num)⟩

/-- Lift the fixed copy with zero velocity and reflected copy with
velocity two in the original horizontal-anchor coordinates. -/
def fixedLift : P →ₗ[ℝ] Lift where
  toFun p := (p.1,p.2,0)
  map_add' a b := by ext <;> simp
  map_smul' c p := by ext <;> simp

def reflectedLift (c : P) : P →ᵃ[ℝ] Lift where
  toFun p := (2*c.1-p.1,2*c.2-p.2,2)
  linear := -fixedLift
  map_vadd' p v := by
    apply Prod.ext
    · change 2*c.1-(v.1+p.1) = -v.1+(2*c.1-p.1)
      ring
    · apply Prod.ext
      · change 2*c.2-(v.2+p.2) = -v.2+(2*c.2-p.2)
        ring
      · simp [fixedLift]

theorem fixedLift_continuous : Continuous fixedLift := by
  change Continuous (fun p : P => (p.1,p.2,(0:ℝ)))
  fun_prop

theorem reflectedLift_continuous (c : P) : Continuous (reflectedLift c) := by
  change Continuous (fun p : P => (2*c.1-p.1,2*c.2-p.2,(2:ℝ)))
  fun_prop

/-- The convex hull of two nonempty compact convex sets is the
continuous image of their product with a compact interval. This
uses the existing convexJoin identity, not a finite sampling grid. -/
theorem compact_convex_union (A B : Set Lift) (ha : IsCompact A) (hb : IsCompact B)
    (hca : Convex ℝ A) (hcb : Convex ℝ B) (hna : A.Nonempty) (hnb : B.Nonempty) :
    IsCompact (convexHull ℝ (A∪B)) := by
  rw [hca.convexHull_union hcb hna hnb]
  have he : convexJoin ℝ A B =
      (fun p : ℝ × Lift × Lift => (1-p.1) • p.2.1 + p.1 • p.2.2) ''
        (Icc (0:ℝ) 1 ×ˢ (A ×ˢ B)) := by
    ext z
    constructor
    · intro hz
      obtain ⟨a,ha',b,hb',u,v,hu,hv,huv,rfl⟩ := mem_convexJoin.mp hz
      exact ⟨(v,a,b),⟨⟨hv,by linarith⟩,ha',hb'⟩,by change (1-v) • a+v • b=u • a+v • b; rw [show 1-v=u by linarith]⟩
    · rintro ⟨⟨v,a,b⟩,⟨⟨hv,hv1⟩,ha',hb'⟩,rfl⟩
      exact mem_convexJoin.mpr ⟨a,ha',b,hb',1-v,v,sub_nonneg.mpr hv1,hv,by ring,rfl⟩
  rw [he]
  exact (isCompact_Icc.prod (ha.prod hb)).image (by fun_prop)

def liftedReflection (C : Set P) (c : P) : Set Lift :=
  convexHull ℝ ((fixedLift '' C) ∪ ((reflectedLift c) '' C))

def horizontalAnchor (c : P) (t : ℝ) : P := (c.1,c.2+t)

def reflectedHull (C : Set P) (c : P) (t : ℝ) : Set P :=
  convexHull ℝ (C ∪ (fun p => (2:ℝ) • horizontalAnchor c t-p) '' C)

theorem liftedReflection_compact (C : Set P) (c : P) (hc : IsCompact C)
    (hv : Convex ℝ C) (hn : C.Nonempty) : IsCompact (liftedReflection C c) := by
  exact compact_convex_union _ _ (hc.image fixedLift_continuous) (hc.image (reflectedLift_continuous c))
    (hv.linear_image fixedLift) (hv.affine_image (reflectedLift c)) (hn.image _) (hn.image _)

theorem liftedReflection_convex (C : Set P) (c : P) :
    Convex ℝ (liftedReflection C c) := convex_convexHull _ _

theorem exact_reflected_shadow (C : Set P) (c : P) (t : ℝ) :
    shadow (liftedReflection C c) t=reflectedHull C c t := by
  unfold shadow liftedReflection reflectedHull
  rw [(read t).image_convexHull,image_union,image_image,image_image]
  have hfix : (fun p : P => read t (fixedLift p)) = id := by
    funext p
    apply Prod.ext <;> simp [read,fixedLift]
  have href : (fun p : P => read t (reflectedLift c p)) =
      fun p => (2:ℝ) • horizontalAnchor c t-p := by
    funext p
    apply Prod.ext <;> simp [read,reflectedLift,horizontalAnchor,smul_eq_mul]; ring
  rw [hfix,href,image_id]

/-- Actual reflected-hull area is convex along a horizontal anchor
line for every nonempty compact convex planar body. An invertible
affine chart can align any nonzero edge direction horizontally. -/
theorem reflected_area_convex (C : Set P) (c : P) (hc : IsCompact C)
    (hv : Convex ℝ C) (hn : C.Nonempty) :
    ConvexOn ℝ univ (fun t => (volume (reflectedHull C c t)).toReal) := by
  have h := shadow_area_convex (liftedReflection C c)
      (liftedReflection_compact C c hc hv hn) (liftedReflection_convex C c)
  simpa only [exact_reflected_shadow] using h

theorem reflected_three_readings (C : Set P) (c : P) (hc : IsCompact C)
    (hv : Convex ℝ C) (hn : C.Nonempty) (r : ℝ) :
    ((volume (reflectedHull C c 0)).toReal=r ∧
      (volume (reflectedHull C c (1/2))).toReal=r ∧
      (volume (reflectedHull C c 1)).toReal=r) ↔
    (∀ t, 0≤t → t≤1 → (volume (reflectedHull C c t)).toReal=r) :=
  endpoint_midpoint_constancy _ (reflected_area_convex C c hc hv hn) r

#print axioms fixedLift_continuous
#print axioms reflectedLift_continuous
#print axioms compact_convex_union
#print axioms liftedReflection_compact
#print axioms liftedReflection_convex
#print axioms exact_reflected_shadow
#print axioms reflected_area_convex
#print axioms reflected_three_readings
#print axioms exact_slice
#print axioms read_continuous
#print axioms longitudinal_continuous
#print axioms shadow_compact
#print axioms shadow_convex
#print axioms fiber_compact
#print axioms fiber_convex
#print axioms slice_compact
#print axioms slice_convex
#print axioms longitudinal_affine
#print axioms compact_interval
#print axioms slice_measure_convex
#print axioms shadow_fubini
#print axioms slice_measurable
#print axioms shadow_volume_convex
#print axioms shadow_area_convex
#print axioms endpoint_midpoint_constancy
end ReflectedAreaConvexity
