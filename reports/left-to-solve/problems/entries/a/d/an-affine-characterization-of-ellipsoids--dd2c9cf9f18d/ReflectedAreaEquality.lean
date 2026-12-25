import ReflectedAreaConvexity
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

open Set MeasureTheory
open scoped ENNReal
namespace ReflectedAreaEquality
open ReflectedAreaConvexity

/-- The same actual lower and upper lifted points are extrema at
both original parameters. Empty fibers need no witnesses. -/
def shared (S : Set Lift) (y s t : ℝ) : Prop :=
  (fiber S y).Nonempty → ∃ lo∈fiber S y, ∃ hi∈fiber S y,
    ∀ z∈fiber S y,
      longitudinal s lo ≤ longitudinal s z ∧ longitudinal s z ≤ longitudinal s hi ∧
      longitudinal t lo ≤ longitudinal t z ∧ longitudinal t z ≤ longitudinal t hi

theorem slice_bounds (S : Set Lift) (y t l u : ℝ) (p : P) (hp : p∈fiber S y)
    (he : slice S t y=Icc l u) :
    l≤longitudinal t p ∧ longitudinal t p≤u := by
  have hm : longitudinal t p∈slice S t y := by rw [exact_slice]; exact ⟨p,hp,rfl⟩
  rwa [he] at hm

theorem slice_witness (S : Set Lift) (y t l u : ℝ) (hlu : l≤u)
    (he : slice S t y=Icc l u) :
    (∃ p∈fiber S y, longitudinal t p=l) ∧
    (∃ p∈fiber S y, longitudinal t p=u) := by
  have hl : l∈slice S t y := by rw [he]; exact ⟨le_rfl,hlu⟩
  have hu : u∈slice S t y := by rw [he]; exact ⟨hlu,le_rfl⟩
  rw [exact_slice] at hl hu
  exact ⟨hl,hu⟩

/-- Recover the unique lower and upper readings of a compact convex
fiber from actual extremizing points. The points themselves need not
be unique. -/
theorem slice_interval_of_extrema (S : Set Lift) (hv : Convex ℝ S)
    (y t : ℝ) (lo hi : P) (hl : lo∈fiber S y) (hh : hi∈fiber S y)
    (h : ∀ z∈fiber S y, longitudinal t lo≤longitudinal t z ∧ longitudinal t z≤longitudinal t hi) :
    slice S t y = Icc (longitudinal t lo) (longitudinal t hi) := by
  have hle := (h hi hh).1
  apply Subset.antisymm
  · rw [exact_slice]
    rintro _ ⟨p,hp,rfl⟩
    exact h p hp
  · rw [← segment_eq_Icc hle]
    apply (slice_convex S hv t y).segment_subset
    · rw [exact_slice]; exact ⟨lo,hl,rfl⟩
    · rw [exact_slice]; exact ⟨hi,hh,rfl⟩

theorem slice_eq_shared (S : Set Lift) (hc : IsCompact S) (hv : Convex ℝ S)
    (s t α β y : ℝ) (ha : 0<α) (hb : 0<β) (hab : α+β=1)
    (heq : volume (slice S (α*s+β*t) y)=
      ENNReal.ofReal α*volume (slice S s y)+ENNReal.ofReal β*volume (slice S t y)) :
    shared S y s t := by
  intro hn
  let m := α*s+β*t
  have hnon (r : ℝ) : (slice S r y).Nonempty := by
    rw [exact_slice]; exact hn.image _
  obtain ⟨ls,us,hls,hes⟩ := compact_interval _ (slice_compact S hc s y) (slice_convex S hv s y) (hnon s)
  obtain ⟨lt,ut,hlt,het⟩ := compact_interval _ (slice_compact S hc t y) (slice_convex S hv t y) (hnon t)
  obtain ⟨lm,um,hlm,hem⟩ := compact_interval _ (slice_compact S hc m y) (slice_convex S hv m y) (hnon m)
  obtain ⟨⟨lo,hlo,hloeq⟩,⟨hi,hhi,hhieq⟩⟩ := slice_witness S y m lm um hlm hem
  have hloS := slice_bounds S y s ls us lo hlo hes
  have hloT := slice_bounds S y t lt ut lo hlo het
  have hhiS := slice_bounds S y s ls us hi hhi hes
  have hhiT := slice_bounds S y t lt ut hi hhi het
  change longitudinal (α*s+β*t) lo=lm at hloeq
  change longitudinal (α*s+β*t) hi=um at hhieq
  rw [longitudinal_affine lo s t α β hab] at hloeq
  rw [longitudinal_affine hi s t α β hab] at hhieq
  have hlow : α*ls+β*lt≤lm := by
    rw [← hloeq]
    exact add_le_add (mul_le_mul_of_nonneg_left hloS.1 ha.le) (mul_le_mul_of_nonneg_left hloT.1 hb.le)
  have hup : um≤α*us+β*ut := by
    rw [← hhieq]
    exact add_le_add (mul_le_mul_of_nonneg_left hhiS.2 ha.le) (mul_le_mul_of_nonneg_left hhiT.2 hb.le)
  have hw : um-lm=α*(us-ls)+β*(ut-lt) := by
    change volume (slice S m y)=_ at heq
    rw [hem,hes,het,Real.volume_Icc,Real.volume_Icc,Real.volume_Icc,
      ← ENNReal.ofReal_mul ha.le,← ENNReal.ofReal_mul hb.le,
      ← ENNReal.ofReal_add (mul_nonneg ha.le (sub_nonneg.mpr hls))
        (mul_nonneg hb.le (sub_nonneg.mpr hlt))] at heq
    exact (ENNReal.ofReal_eq_ofReal_iff (sub_nonneg.mpr hlm)
      (add_nonneg (mul_nonneg ha.le (sub_nonneg.mpr hls))
        (mul_nonneg hb.le (sub_nonneg.mpr hlt)))).mp heq
  have hlEq : lm=α*ls+β*lt := by linarith [hw,hup,hlow]
  have huEq : um=α*us+β*ut := by linarith [hw,hup,hlow]
  have hlos : longitudinal s lo=ls := by
    apply le_antisymm ?_ hloS.1
    by_contra! h
    have hp := mul_pos ha (sub_pos.mpr h)
    have hq := mul_nonneg hb.le (sub_nonneg.mpr hloT.1)
    linarith [hloeq,hlEq]
  have hlot : longitudinal t lo=lt := by
    apply le_antisymm ?_ hloT.1
    by_contra! h
    have hp := mul_nonneg ha.le (sub_nonneg.mpr hloS.1)
    have hq := mul_pos hb (sub_pos.mpr h)
    linarith [hloeq,hlEq]
  have hhis : longitudinal s hi=us := by
    apply le_antisymm hhiS.2
    by_contra! h
    have hp := mul_pos ha (sub_pos.mpr h)
    have hq := mul_nonneg hb.le (sub_nonneg.mpr hhiT.2)
    linarith [hhieq,huEq]
  have hhit : longitudinal t hi=ut := by
    apply le_antisymm hhiT.2
    by_contra! h
    have hp := mul_nonneg ha.le (sub_nonneg.mpr hhiS.2)
    have hq := mul_pos hb (sub_pos.mpr h)
    linarith [hhieq,huEq]
  refine ⟨lo,hlo,hi,hhi,?_⟩
  intro z hz
  rw [hlos,hlot,hhis,hhit]
  have hs := slice_bounds S y s ls us z hz hes
  have ht := slice_bounds S y t lt ut z hz het
  exact ⟨hs.1,hs.2,ht.1,ht.2⟩

/-- The common witnesses remain extremizers for every intermediate
parameter and still certify exact slice length. -/
theorem shared_persists (S : Set Lift) (s t α β y : ℝ)
    (ha : 0≤α) (hb : 0≤β) (hab : α+β=1)
    (lo hi : P)
    (h : ∀ z∈fiber S y,
      longitudinal s lo≤longitudinal s z ∧ longitudinal s z≤longitudinal s hi ∧
      longitudinal t lo≤longitudinal t z ∧ longitudinal t z≤longitudinal t hi) :
    ∀ z∈fiber S y, longitudinal (α*s+β*t) lo≤longitudinal (α*s+β*t) z ∧
      longitudinal (α*s+β*t) z≤longitudinal (α*s+β*t) hi := by
  intro z hz
  obtain ⟨h1,h2,h3,h4⟩ := h z hz
  simp only [longitudinal_affine _ s t α β hab]
  exact ⟨add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h3 hb),
    add_le_add (mul_le_mul_of_nonneg_left h2 ha) (mul_le_mul_of_nonneg_left h4 hb)⟩

theorem shared_slice_eq (S : Set Lift) (hv : Convex ℝ S) (s t α β y : ℝ)
    (ha : 0≤α) (hb : 0≤β) (hab : α+β=1) (h : shared S y s t) :
    volume (slice S (α*s+β*t) y)=
      ENNReal.ofReal α*volume (slice S s y)+ENNReal.ofReal β*volume (slice S t y) := by
  by_cases hn : (fiber S y).Nonempty
  · obtain ⟨lo,hlo,hi,hhi,he⟩ := h hn
    have hs (z : P) (hz : z∈fiber S y) : longitudinal s lo≤longitudinal s z ∧ longitudinal s z≤longitudinal s hi := ⟨(he z hz).1,(he z hz).2.1⟩
    have ht (z : P) (hz : z∈fiber S y) : longitudinal t lo≤longitudinal t z ∧ longitudinal t z≤longitudinal t hi := ⟨(he z hz).2.2.1,(he z hz).2.2.2⟩
    have hmid := shared_persists S s t α β y ha hb hab lo hi he
    rw [slice_interval_of_extrema S hv y _ lo hi hlo hhi hmid,
      slice_interval_of_extrema S hv y s lo hi hlo hhi hs,
      slice_interval_of_extrema S hv y t lo hi hlo hhi ht,
      Real.volume_Icc,Real.volume_Icc,Real.volume_Icc,
      ← ENNReal.ofReal_mul ha,← ENNReal.ofReal_mul hb,
      ← ENNReal.ofReal_add (mul_nonneg ha (sub_nonneg.mpr (hs hi hhi).1))
        (mul_nonneg hb (sub_nonneg.mpr (ht hi hhi).1))]
    congr 1
    rw [longitudinal_affine hi s t α β hab,longitudinal_affine lo s t α β hab]
    ring
  · have he : fiber S y=∅ := Set.not_nonempty_iff_eq_empty.mp hn
    rw [exact_slice,exact_slice,exact_slice,he,image_empty]
    simp

/-- Pointwise nonnegative width defects cannot cancel under the
Lebesgue integral. Equality of actual areas therefore implies
equality of almost every slice. -/
theorem area_eq_slice_ae (S : Set Lift) (hc : IsCompact S) (hv : Convex ℝ S)
    (s t α β : ℝ) (ha : 0≤α) (hb : 0≤β) (hab : α+β=1)
    (he : volume (shadow S (α*s+β*t)) =
      ENNReal.ofReal α*volume (shadow S s)+ENNReal.ofReal β*volume (shadow S t)) :
    ∀ᵐ y : ℝ, volume (slice S (α*s+β*t) y)=
      ENNReal.ofReal α*volume (slice S s y)+ENNReal.ofReal β*volume (slice S t y) := by
  let f := fun y : ℝ => volume (slice S (α*s+β*t) y)
  let g := fun y : ℝ => ENNReal.ofReal α*volume (slice S s y)+ENNReal.ofReal β*volume (slice S t y)
  have hfg : f ≤ᵐ[volume] g := Filter.Eventually.of_forall
    (fun y => slice_measure_convex S hc hv s t α β y ha hb hab)
  have hf : (∫⁻ y, f y)≠⊤ := by
    dsimp [f]
    rw [← shadow_fubini S hc]
    exact (shadow_compact S hc _).measure_lt_top.ne
  have hg : Measurable g := ((slice_measurable S hc s).const_mul _).add ((slice_measurable S hc t).const_mul _)
  have hin : (∫⁻ y, g y) ≤ ∫⁻ y, f y := by
    dsimp [g,f]
    rw [lintegral_add_left ((slice_measurable S hc s).const_mul _),
      lintegral_const_mul _ (slice_measurable S hc s),
      lintegral_const_mul _ (slice_measurable S hc t),
      ← shadow_fubini S hc,← shadow_fubini S hc,← shadow_fubini S hc]
    exact he.symm.le
  exact ae_eq_of_ae_le_of_lintegral_le hfg hf hg.aemeasurable hin

/-- Equality of the areas at a genuinely intermediate parameter is
equivalent to simultaneous upper and lower extreme witnesses on
almost every unchanged lifted fiber. -/
theorem area_eq_iff_shared_ae (S : Set Lift) (hc : IsCompact S) (hv : Convex ℝ S)
    (s t α β : ℝ) (ha : 0<α) (hb : 0<β) (hab : α+β=1) :
    volume (shadow S (α*s+β*t)) =
      ENNReal.ofReal α*volume (shadow S s)+ENNReal.ofReal β*volume (shadow S t) ↔
    ∀ᵐ y : ℝ, shared S y s t := by
  constructor
  · intro h
    exact (area_eq_slice_ae S hc hv s t α β ha.le hb.le hab h).mono
      (fun y hy => slice_eq_shared S hc hv s t α β y ha hb hab hy)
  · intro h
    have he := h.mono (fun y hy => shared_slice_eq S hv s t α β y ha.le hb.le hab hy)
    rw [shadow_fubini S hc,shadow_fubini S hc,shadow_fubini S hc]
    calc
      (∫⁻ y : ℝ, volume (slice S (α*s+β*t) y)) =
        ∫⁻ y : ℝ, ENNReal.ofReal α*volume (slice S s y)+ENNReal.ofReal β*volume (slice S t y) :=
        lintegral_congr_ae he
      _ = _ := by rw [lintegral_add_left ((slice_measurable S hc s).const_mul _),
        lintegral_const_mul _ (slice_measurable S hc s),
        lintegral_const_mul _ (slice_measurable S hc t)]

/-- The original reflected copies have a fixed lifted carrier.
Equality at the midpoint is exactly preservation of the upper and
lower extremizing lifted points for almost every transverse height. -/
theorem reflected_midpoint_iff_shared_ae (C : Set P) (c : P) (hc : IsCompact C)
    (hv : Convex ℝ C) (hn : C.Nonempty) :
    volume (reflectedHull C c (1/2)) =
      ENNReal.ofReal (1/2)*volume (reflectedHull C c 0)+
      ENNReal.ofReal (1/2)*volume (reflectedHull C c 1) ↔
      ∀ᵐ y : ℝ, shared (liftedReflection C c) y 0 1 := by
  have he := area_eq_iff_shared_ae (liftedReflection C c)
    (liftedReflection_compact C c hc hv hn) (liftedReflection_convex C c)
    0 1 (1/2) (1/2) (by norm_num) (by norm_num) (by norm_num)
  simpa [exact_reflected_shadow] using he

/-- Allow independent endpoint witnesses only if they share exactly
the same transverse coordinate. The true intermediate shadow uses
the same lifted point at both ends, so is contained in this set. -/
def sectionMix (S : Set Lift) (s t α β : ℝ) : Set P :=
  {z | ∃ p∈shadow S s, ∃ q∈shadow S t, p.1=q.1 ∧ z=α • p+β • q}

theorem shadow_subset_mix (S : Set Lift) (s t α β : ℝ) (hab : α+β=1) :
    shadow S (α*s+β*t) ⊆ sectionMix S s t α β := by
  rintro _ ⟨p,hp,rfl⟩
  refine ⟨read s p,⟨p,hp,rfl⟩,read t p,⟨p,hp,rfl⟩,rfl,?_⟩
  apply Prod.ext
  · change p.1=α*p.1+β*p.1
    linear_combination -p.1*hab
  · change longitudinal (α*s+β*t) p.2=α*longitudinal s p.2+β*longitudinal t p.2
    exact longitudinal_affine _ _ _ _ _ hab

theorem sectionMix_convex (S : Set Lift) (hv : Convex ℝ S) (s t α β : ℝ) :
    Convex ℝ (sectionMix S s t α β) := by
  rintro z ⟨p,hp,q,hq,hpq,rfl⟩ z' ⟨p',hp',q',hq',hpq',rfl⟩ u v hu hv' huv
  refine ⟨u • p+v • p',shadow_convex S hv s hp hp' hu hv' huv,
    u • q+v • q',shadow_convex S hv t hq hq' hu hv' huv,?_,?_⟩
  · change u*p.1+v*p'.1=u*q.1+v*q'.1
    rw [hpq,hpq']
  · module

/-- At a height where common extremes exist, mixing arbitrary
endpoint witnesses adds no actual point at the intermediate time. -/
theorem mix_point_recover (S : Set Lift) (hv : Convex ℝ S) (s t α β : ℝ)
    (ha : 0≤α) (hb : 0≤β) (hab : α+β=1) (z : P)
    (hz : z∈sectionMix S s t α β) (h : shared S z.1 s t) :
    z∈shadow S (α*s+β*t) := by
  obtain ⟨p,hp,q,hq,hpq,he⟩ := hz
  have hz1 : z.1=p.1 := by
    rw [he]
    change α*p.1+β*q.1=p.1
    rw [← hpq]
    linear_combination p.1*hab
  have hps : p.2∈slice S s z.1 := by
    unfold slice
    rw [mem_preimage,hz1]
    simpa using hp
  have hqt : q.2∈slice S t z.1 := by
    unfold slice
    rw [mem_preimage,hz1,hpq]
    simpa using hq
  have hn : (fiber S z.1).Nonempty := by
    rw [exact_slice] at hps
    obtain ⟨a,ha,_⟩ := hps
    exact ⟨a,ha⟩
  obtain ⟨lo,hlo,hi,hhi,hex⟩ := h hn
  have hs (x : P) (hx : x∈fiber S z.1) :
      longitudinal s lo≤longitudinal s x ∧ longitudinal s x≤longitudinal s hi :=
    ⟨(hex x hx).1,(hex x hx).2.1⟩
  have ht (x : P) (hx : x∈fiber S z.1) :
      longitudinal t lo≤longitudinal t x ∧ longitudinal t x≤longitudinal t hi :=
    ⟨(hex x hx).2.2.1,(hex x hx).2.2.2⟩
  have hmid := shared_persists S s t α β z.1 ha hb hab lo hi hex
  rw [slice_interval_of_extrema S hv _ _ lo hi hlo hhi hs] at hps
  rw [slice_interval_of_extrema S hv _ _ lo hi hlo hhi ht] at hqt
  have hm : z.2∈slice S (α*s+β*t) z.1 := by
    rw [slice_interval_of_extrema S hv _ _ lo hi hlo hhi hmid,
      longitudinal_affine lo s t α β hab,longitudinal_affine hi s t α β hab]
    have hz2 : z.2=α*p.2+β*q.2 := congrArg Prod.snd he
    rw [hz2]
    exact ⟨add_le_add (mul_le_mul_of_nonneg_left hps.1 ha) (mul_le_mul_of_nonneg_left hqt.1 hb),
      add_le_add (mul_le_mul_of_nonneg_left hps.2 ha) (mul_le_mul_of_nonneg_left hqt.2 hb)⟩
  exact hm

/-- An almost-everywhere recovered mixed section cannot hide a
missing point in a full-dimensional convex shadow: a missing point
would imply an open gap, and hence a positive-measure interval of
transverse readings. -/
theorem exact_mix_of_shared_ae (S : Set Lift) (hc : IsCompact S) (hv : Convex ℝ S)
    (s t α β : ℝ) (ha : 0≤α) (hb : 0≤β) (hab : α+β=1)
    (hint : (interior (shadow S (α*s+β*t))).Nonempty)
    (h : ∀ᵐ y : ℝ, shared S y s t) :
    shadow S (α*s+β*t)=sectionMix S s t α β := by
  let T := shadow S (α*s+β*t)
  let M := sectionMix S s t α β
  have hs : T⊆M := shadow_subset_mix S s t α β hab
  have hM : Convex ℝ M := sectionMix_convex S hv s t α β
  have hi : (interior M).Nonempty := hint.mono (interior_mono hs)
  have hclosed : IsClosed T := (shadow_compact S hc _).isClosed
  apply Subset.antisymm hs
  intro z hz
  by_contra hn
  have hzcl : z∈closure (interior M) := by
    rw [hM.closure_interior_eq_closure_of_nonempty_interior hi]
    exact subset_closure hz
  obtain ⟨q,hqT,hqM⟩ := (mem_closure_iff_nhds.mp hzcl) Tᶜ (hclosed.isOpen_compl.mem_nhds hn)
  let U : Set ℝ := (fun y => (y,q.2)) ⁻¹' (Tᶜ ∩ interior M)
  have hU : IsOpen U := (hclosed.isOpen_compl.inter isOpen_interior).preimage (by fun_prop)
  have hUne : U.Nonempty := ⟨q.1,hqT,hqM⟩
  have hbad : U⊆{y | ¬ shared S y s t} := by
    intro y hy
    change (y,q.2) ∈ Tᶜ ∩ interior M at hy
    intro hy'
    exact hy.1 (mix_point_recover S hv s t α β ha hb hab _ (interior_subset hy.2) hy')
  have hzero := measure_mono_null hbad (ae_iff.mp h)
  exact (ne_of_gt (hU.measure_pos volume hUne)) hzero

/-- Every transverse height is now recovered, including endpoint
heights of the projection: the independently mixed extrema are
actual intermediate points, so the slice width is exactly affine. -/
theorem exact_mix_slice_eq (S : Set Lift) (hc : IsCompact S) (hv : Convex ℝ S)
    (s t α β y : ℝ) (ha : 0≤α) (hb : 0≤β) (hab : α+β=1)
    (he : shadow S (α*s+β*t)=sectionMix S s t α β) :
    volume (slice S (α*s+β*t) y)=
      ENNReal.ofReal α*volume (slice S s y)+ENNReal.ofReal β*volume (slice S t y) := by
  by_cases hn : (fiber S y).Nonempty
  · have hnon (r : ℝ) : (slice S r y).Nonempty := by rw [exact_slice]; exact hn.image _
    obtain ⟨ls,us,hls,hes⟩ := compact_interval _ (slice_compact S hc s y) (slice_convex S hv s y) (hnon s)
    obtain ⟨lt,ut,hlt,het⟩ := compact_interval _ (slice_compact S hc t y) (slice_convex S hv t y) (hnon t)
    have hm (a b : ℝ) (ha' : a∈slice S s y) (hb' : b∈slice S t y) :
        α*a+β*b∈slice S (α*s+β*t) y := by
      change (y,α*a+β*b)∈shadow S (α*s+β*t)
      rw [he]
      exact ⟨(y,a),ha',(y,b),hb',rfl,Prod.ext (by change y=α*y+β*y; linear_combination -y*hab) rfl⟩
    have hlow := hm ls lt (by rw [hes]; exact ⟨le_rfl,hls⟩) (by rw [het]; exact ⟨le_rfl,hlt⟩)
    have hup := hm us ut (by rw [hes]; exact ⟨hls,le_rfl⟩) (by rw [het]; exact ⟨hlt,le_rfl⟩)
    have hle : α*ls+β*lt≤α*us+β*ut :=
      add_le_add (mul_le_mul_of_nonneg_left hls ha) (mul_le_mul_of_nonneg_left hlt hb)
    have hsub : Icc (α*ls+β*lt) (α*us+β*ut) ⊆ slice S (α*s+β*t) y := by
      rw [← segment_eq_Icc hle]
      exact (slice_convex S hv _ _).segment_subset hlow hup
    apply le_antisymm (slice_measure_convex S hc hv s t α β y ha hb hab)
    calc
      _ = volume (Icc (α*ls+β*lt) (α*us+β*ut)) := by
        rw [hes,het,Real.volume_Icc,Real.volume_Icc,Real.volume_Icc,
          ← ENNReal.ofReal_mul ha,← ENNReal.ofReal_mul hb,
          ← ENNReal.ofReal_add (mul_nonneg ha (sub_nonneg.mpr hls)) (mul_nonneg hb (sub_nonneg.mpr hlt))]
        congr 1
        ring
      _ ≤ _ := measure_mono hsub
  · have h := Set.not_nonempty_iff_eq_empty.mp hn
    rw [exact_slice,exact_slice,exact_slice,h,image_empty]
    simp

theorem area_eq_iff_shared_all (S : Set Lift) (hc : IsCompact S) (hv : Convex ℝ S)
    (s t α β : ℝ) (ha : 0<α) (hb : 0<β) (hab : α+β=1)
    (hint : (interior (shadow S (α*s+β*t))).Nonempty) :
    volume (shadow S (α*s+β*t)) =
      ENNReal.ofReal α*volume (shadow S s)+ENNReal.ofReal β*volume (shadow S t) ↔
    ∀ y : ℝ, shared S y s t := by
  refine ⟨?_,fun h => (area_eq_iff_shared_ae S hc hv s t α β ha hb hab).mpr (Filter.Eventually.of_forall h)⟩
  intro h y
  have he := exact_mix_of_shared_ae S hc hv s t α β ha.le hb.le hab hint
    ((area_eq_iff_shared_ae S hc hv s t α β ha hb hab).mp h)
  exact slice_eq_shared S hc hv s t α β y ha hb hab
    (exact_mix_slice_eq S hc hv s t α β y ha.le hb.le hab he)

theorem reflected_midpoint_iff_shared_all (C : Set P) (c : P) (hc : IsCompact C)
    (hv : Convex ℝ C) (hint : (interior C).Nonempty) :
    volume (reflectedHull C c (1/2)) =
      ENNReal.ofReal (1/2)*volume (reflectedHull C c 0)+
      ENNReal.ofReal (1/2)*volume (reflectedHull C c 1) ↔
      ∀ y : ℝ, shared (liftedReflection C c) y 0 1 := by
  have hne : C.Nonempty := hint.mono interior_subset
  have hI : (interior (shadow (liftedReflection C c) ((1/2:ℝ)*0+(1/2)*1))).Nonempty := by
    rw [exact_reflected_shadow]
    exact hint.mono (interior_mono (subset_union_left.trans (subset_convexHull ℝ _)))
  have he := area_eq_iff_shared_all (liftedReflection C c)
    (liftedReflection_compact C c hc hv hne) (liftedReflection_convex C c)
    0 1 (1/2) (1/2) (by norm_num) (by norm_num) (by norm_num) hI
  simpa [exact_reflected_shadow] using he

#print axioms shadow_subset_mix
#print axioms sectionMix_convex
#print axioms mix_point_recover
#print axioms exact_mix_of_shared_ae
#print axioms exact_mix_slice_eq
#print axioms area_eq_iff_shared_all
#print axioms reflected_midpoint_iff_shared_all
#print axioms slice_bounds
#print axioms slice_witness
#print axioms slice_interval_of_extrema
#print axioms slice_eq_shared
#print axioms shared_persists
#print axioms shared_slice_eq
#print axioms area_eq_slice_ae
#print axioms area_eq_iff_shared_ae
#print axioms reflected_midpoint_iff_shared_ae
end ReflectedAreaEquality
