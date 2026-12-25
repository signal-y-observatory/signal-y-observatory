import SmoothTangentWitness

open Set MeasureTheory
open scoped ENNReal
namespace SmoothTangentArea
open ReflectedAreaConvexity ReflectedAreaEquality SharedEdgeVertexPair PolygonSupportVelocity SmoothTangentWitness

noncomputable def widthDelta (p q : P) (y : ℝ) : ℝ :=
  upperVelocity p q y+upperVelocity p q (-y)-2

/-- Reuse the zero-anchor extremizers as admissible points at the
new anchor. The inequality does not require them to remain extrema. -/
theorem slice_lower_gain (C : Set P) (hc : IsCompact C) (hv : Convex ℝ C) (p q : P)
    (hp : p∈C) (hq : q∈C) (hp₁ : 0<p.1) (hq₁ : 0<q.1)
    (hside : ∀ u∈C,0≤u.1) (hs : supportsZero C p q)
    (y t : ℝ) (hy : (fiber (liftedReflection C 0) y).Nonempty)
    (ht : 0≤t*widthDelta p q y) :
    volume (slice (liftedReflection C 0) 0 y)+ENNReal.ofReal (t*widthDelta p q y)
      ≤ volume (slice (liftedReflection C 0) t y) := by
  let S := liftedReflection C 0
  obtain ⟨lo,hlo,hi,hhi,he,hread⟩ := zero_width_witness C hc hv p q hp hq hp₁ hq₁ hside hs y hy
  have hzero : longitudinal 0 lo≤longitudinal 0 hi := (slice_bounds S y 0 _ _ lo hlo he).2
  have hdelta := hread t
  change longitudinal t hi-longitudinal t lo=
    (longitudinal 0 hi-longitudinal 0 lo)+t*widthDelta p q y at hdelta
  have hle : longitudinal t lo≤longitudinal t hi := by linarith
  have hmem (z : P) (hz : z∈fiber S y) : longitudinal t z∈slice S t y := by
    rw [exact_slice]; exact ⟨z,hz,rfl⟩
  have hsub : Icc (longitudinal t lo) (longitudinal t hi)⊆slice S t y := by
    rw [← segment_eq_Icc hle]
    exact (slice_convex S (liftedReflection_convex C 0) t y).segment_subset (hmem lo hlo) (hmem hi hhi)
  change volume (slice S 0 y)+ENNReal.ofReal (t*widthDelta p q y)≤volume (slice S t y)
  rw [he,Real.volume_Icc,← ENNReal.ofReal_add (sub_nonneg.mpr hzero) ht,← hdelta,← Real.volume_Icc]
  exact measure_mono hsub

theorem signed_slice_gain (p q : P) (hp : 0<p.1) (hq : 0<q.1) (y t : ℝ)
    (hsgn : (0≤t ∧ q.1≤p.1) ∨ (t≤0 ∧ p.1≤q.1)) :
    0≤t*widthDelta p q y := by
  unfold widthDelta
  rcases hsgn with ⟨ht,h⟩|⟨ht,h⟩
  · exact mul_nonneg ht (width_sign p q hp hq h y)
  · exact mul_nonneg_of_nonpos_of_nonpos ht (width_sign_reverse p q hp hq h y)

/-- The central interval has exact constant gain per unit tangent
movement. Integrating that interval alone gives a strict linear
lower bound while every other slice contributes nonnegatively. -/
theorem area_linear_gain (C : Set P) (hc : IsCompact C) (hv : Convex ℝ C) (p q : P)
    (hp : p∈C) (hq : q∈C) (hp₁ : 0<p.1) (hq₁ : 0<q.1)
    (hside : ∀ u∈C,0≤u.1) (hs : supportsZero C p q)
    (t : ℝ) (hsgn : (0≤t ∧ q.1≤p.1) ∨ (t≤0 ∧ p.1≤q.1)) :
    volume (reflectedHull C 0 0)+ENNReal.ofReal (t*(2*(p.1-q.1)/(p.1+q.1))) *
      ENNReal.ofReal (2*min p.1 q.1) ≤ volume (reflectedHull C 0 t) := by
  let S := liftedReflection C 0
  have hSc := liftedReflection_compact C 0 hc hv ⟨p,hp⟩
  let d := min p.1 q.1
  have hd : 0<d := lt_min hp₁ hq₁
  let c := ENNReal.ofReal (t*(2*(p.1-q.1)/(p.1+q.1)))
  let I := Ioo (-d) d
  let W (y : ℝ) := volume (slice S 0 y)
  let G := I.indicator (fun _ : ℝ=>c)
  have hpoint (y : ℝ) : W y+G y≤volume (slice S t y) := by
    by_cases hy : y∈I
    · have hy' : |y|≤min p.1 q.1 := abs_le.mpr ⟨hy.1.le,hy.2.le⟩
      have hy₀ : -q.1≤y := by have := min_le_right p.1 q.1; unfold I d at hy; linarith [hy.1]
      have hy₁ : y≤p.1 := by have := min_le_left p.1 q.1; unfold I d at hy; linarith [hy.2]
      have hn := bridge_nonempty C p q hp hq hp₁ hq₁ y hy₀ hy₁
      have hg := slice_lower_gain C hc hv p q hp hq hp₁ hq₁ hside hs y t hn (signed_slice_gain p q hp₁ hq₁ y t hsgn)
      rw [show widthDelta p q y=2*(p.1-q.1)/(p.1+q.1) from width_center p q hp₁ hq₁ y hy'] at hg
      simpa only [W,G,Set.indicator_of_mem hy,c,S] using hg
    · unfold G; rw [Set.indicator_of_notMem hy,add_zero]
      by_cases hn : (fiber S y).Nonempty
      · have hg := slice_lower_gain C hc hv p q hp hq hp₁ hq₁ hside hs y t hn (signed_slice_gain p q hp₁ hq₁ y t hsgn)
        exact (le_self_add (a:=W y) (b:=ENNReal.ofReal (t*widthDelta p q y))).trans hg
      · have he := Set.not_nonempty_iff_eq_empty.mp hn
        simp [W,exact_slice,he]
  have hInt : (∫⁻ y : ℝ, W y+G y)≤∫⁻ y : ℝ,volume (slice S t y) :=
    lintegral_mono hpoint
  have hW : Measurable W := slice_measurable S hSc 0
  rw [lintegral_add_left hW] at hInt
  unfold W G at hInt
  rw [lintegral_indicator_const isOpen_Ioo.measurableSet,Real.volume_Ioo,← shadow_fubini S hSc,← shadow_fubini S hSc] at hInt
  unfold S at hInt
  rw [exact_reflected_shadow,exact_reflected_shadow] at hInt
  simpa [d,I,c,show d- -d=2*d by ring] using hInt

/-- Real area version of the linear lower bound, without any
finite-vertex assumption. -/
theorem real_area_linear_gain (C : Set P) (hc : IsCompact C) (hv : Convex ℝ C) (p q : P)
    (hp : p∈C) (hq : q∈C) (hp₁ : 0<p.1) (hq₁ : 0<q.1)
    (hside : ∀ u∈C,0≤u.1) (hs : supportsZero C p q)
    (t : ℝ) (hsgn : (0≤t ∧ q.1≤p.1) ∨ (t≤0 ∧ p.1≤q.1)) :
    (volume (reflectedHull C 0 0)).toReal+
      (t*(2*(p.1-q.1)/(p.1+q.1)))*(2*min p.1 q.1)≤
      (volume (reflectedHull C 0 t)).toReal := by
  have hS := liftedReflection_compact C 0 hc hv ⟨p,hp⟩
  have hfin (r : ℝ) : volume (reflectedHull C 0 r)≠⊤ := by
    rw [← exact_reflected_shadow]
    exact (shadow_compact _ hS _).measure_lt_top.ne
  have h := area_linear_gain C hc hv p q hp hq hp₁ hq₁ hside hs t hsgn
  have he := ENNReal.toReal_mono (hfin t) h
  have hnn : 0≤t*(2*(p.1-q.1)/(p.1+q.1)) := by
    have h := signed_slice_gain p q hp₁ hq₁ 0 t hsgn
    unfold widthDelta at h
    rw [width_center p q hp₁ hq₁ 0 (show |(0:ℝ)|≤min p.1 q.1 by rw [abs_zero]; exact le_min hp₁.le hq₁.le)] at h
    exact h
  have hd : 0≤2*min p.1 q.1 := by positivity
  rw [ENNReal.toReal_add (hfin 0) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
    ENNReal.toReal_mul,ENNReal.toReal_ofReal hnn,ENNReal.toReal_ofReal hd] at he
  exact he

#print axioms slice_lower_gain
#print axioms signed_slice_gain
#print axioms area_linear_gain
#print axioms real_area_linear_gain
end SmoothTangentArea
