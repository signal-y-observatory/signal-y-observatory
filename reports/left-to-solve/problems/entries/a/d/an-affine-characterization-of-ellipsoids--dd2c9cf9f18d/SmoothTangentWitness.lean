import PolygonSupportVelocity

open Set MeasureTheory
open scoped ENNReal
namespace SmoothTangentWitness
open ReflectedAreaConvexity ReflectedAreaEquality ReflectedSupportingEdge SharedEdgeVertexPair PolygonSupportVelocity

/-- Only the single original anchor is used. No supporting direction
is assumed to persist to a second parameter. -/
def supportsZero (C : Set P) (p q : P) : Prop :=
  ∀ z∈C, -upperNumerator 0 p q≤supportRead 0 p q z ∧
    supportRead 0 p q z≤upperNumerator 0 p q

def upperZero (C : Set P) (y : ℝ) (z : P) : Prop :=
  z∈fiber (liftedReflection C 0) y ∧
    ∀ w∈fiber (liftedReflection C 0) y, longitudinal 0 w≤longitudinal 0 z

theorem upper_zero_exists (C : Set P) (hc : IsCompact C) (hv : Convex ℝ C) (hn : C.Nonempty)
    (y : ℝ) (hy : (fiber (liftedReflection C 0) y).Nonempty) :
    ∃ z,upperZero C y z := by
  have hS := liftedReflection_compact C 0 hc hv hn
  have hf := fiber_compact (liftedReflection C 0) hS y
  obtain ⟨u,hu⟩ := (hf.image (longitudinal_continuous 0)).exists_isGreatest (hy.image _)
  obtain ⟨z,hz,rfl⟩ := hu.1
  exact ⟨z,hz,fun w hw=>hu.2 ⟨w,hw,rfl⟩⟩

/-- The actual lifted witness preserves affine support deficits. -/
theorem zero_line_bound (C : Set P) (hv : Convex ℝ C) (p q : P)
    (hs : supportsZero C p q) (y : ℝ) (z : P)
    (hz : z∈fiber (liftedReflection C 0) y) :
    spanHeight p q*longitudinal 0 z-slopeNumerator 0 p q*y≤upperNumerator 0 p q := by
  obtain ⟨u,hu,v,hv',a,b,ha,hb,hab,hy,hz₁,hz₂⟩ := join_coordinates C hv y z hz
  have h₁ := mul_le_mul_of_nonneg_left (hs u hu).2 ha
  have h₂ := mul_le_mul_of_nonneg_left (hs v hv').1 hb
  change spanHeight p q*(z.1+0*z.2)-slopeNumerator 0 p q*y≤_
  rw [hy,hz₁,hz₂]; unfold supportRead at h₁ h₂
  nlinarith [congrArg (fun c : ℝ=>c*upperNumerator 0 p q) hab]

/-- In the bridge interval the original pair supplies an upper
extremizer at zero, with its exact retained reflected weight. -/
theorem bridge_zero_witness (C : Set P) (hv : Convex ℝ C) (p q : P)
    (hp : p∈C) (hq : q∈C) (hp₁ : 0<p.1) (hq₁ : 0<q.1)
    (hs : supportsZero C p q) (y : ℝ) (hy₀ : -q.1≤y) (hy₁ : y≤p.1) :
    ∃ z, upperZero C y z ∧ z.2=2*(p.1-y)/(p.1+q.1) := by
  let D := spanHeight p q
  have hD : 0<D := add_pos hp₁ hq₁
  let b := (p.1-y)/D
  let a := 1-b
  have hb : 0≤b := div_nonneg (by linarith) hD.le
  have hb₁ : b≤1 := (div_le_iff₀ hD).mpr (by unfold D spanHeight; linarith)
  have ha : 0≤a := sub_nonneg.mpr hb₁
  have hab : a+b=1 := by unfold a; ring
  have hbD : b*D=p.1-y := by unfold b; field_simp
  have hy : a*p.1-b*q.1=y := by unfold a D spanHeight at *; nlinarith
  let w : P := (a*p.2-b*q.2,2*b)
  have hw : w∈fiber (liftedReflection C 0) y := by
    rw [← hy]; exact join_member C p q hp hq a b ha hb hab
  have hline : D*longitudinal 0 w-slopeNumerator 0 p q*y=upperNumerator 0 p q := by
    change D*(a*p.2-b*q.2+0*(2*b))-slopeNumerator 0 p q*y=_
    have hpval := (source_support_values p q 0).1
    have hqval := (source_support_values p q 0).2
    unfold D supportRead at *
    nlinarith [congrArg (fun c : ℝ => a*c) hpval,
      congrArg (fun c : ℝ => b*c) hqval,
      congrArg (fun c : ℝ => c*upperNumerator 0 p q) hab,
      congrArg (fun c : ℝ => c*slopeNumerator 0 p q) hy]
  refine ⟨w,⟨hw,?_⟩,?_⟩
  · intro z hz
    have hb := zero_line_bound C hv p q hs y z hz
    apply le_of_mul_le_mul_left ?_ hD
    change D*longitudinal 0 z≤D*longitudinal 0 w
    unfold D at *; linarith
  · change 2*b=_
    unfold b D spanHeight; ring

theorem above_zero_witness (C : Set P) (hv : Convex ℝ C) (p q : P)
    (hp : p∈C) (hp₁ : 0<p.1) (hq₁ : 0<q.1)
    (hside : ∀ u∈C,0≤u.1) (hs : supportsZero C p q)
    (y : ℝ) (hy₁ : p.1<y) (z : P) (hz : upperZero C y z) :
    ∃ Z, upperZero C y Z ∧ Z.2=0 := by
  obtain ⟨u,hu,v,hv',a,b,ha,hb,hab,hy,hz₁,hz₂⟩ := join_coordinates C hv y z hz.1
  have hBu := mul_nonneg hb (hside u hu)
  have hBv := mul_nonneg hb (hside v hv')
  have hyu : y≤u.1 := by nlinarith [congrArg (fun r : ℝ => r*u.1) hab]
  have hden : 0<u.1-p.1 := by linarith
  let r := (y-p.1)/(u.1-p.1)
  have hr₀ : 0≤r := div_nonneg (by linarith) hden.le
  have hrD : r*(u.1-p.1)=y-p.1 := by unfold r; field_simp
  have hra : r≤a := by
    apply le_of_mul_le_mul_right ?_ hden
    rw [hrD]
    nlinarith [mul_nonneg hb hp₁.le,congrArg (fun c : ℝ => c*p.1) hab]
  have hr₁ : r≤1 := by linarith
  let w : P := r • u+(1-r) • p
  have hw : w∈C := hv hu hp hr₀ (sub_nonneg.mpr hr₁) (by ring)
  have hwy : w.1=y := by
    change r*u.1+(1-r)*p.1=y
    linarith [hrD]
  let Z : P := (w.2,0)
  have hZ : Z∈fiber (liftedReflection C 0) y := by
    rw [← hwy]; exact fixed_member C w hw
  have hD : 0<spanHeight p q := add_pos hp₁ hq₁
  have hdom : longitudinal 0 z≤longitudinal 0 Z := by
    let D := spanHeight p q
    let N := slopeNumerator 0 p q
    let U := upperNumerator 0 p q
    have hu' : supportRead 0 p q u≤U := (hs u hu).2
    have hv'' : 2*0*D-U≤supportRead 0 p q v := by simpa [U] using (hs v hv').1
    have hp' : supportRead 0 p q p=U := (source_support_values p q 0).1
    have hgap₁ := mul_nonneg (sub_nonneg.mpr hra) (sub_nonneg.mpr hu')
    have hgap₂ := mul_nonneg hb (sub_nonneg.mpr hv'')
    have hFz : D*longitudinal 0 z-N*y= a*supportRead 0 p q u+b*(2*0*D-supportRead 0 p q v) := by
      change D*(z.1+0*z.2)-N*y=_
      rw [hz₁,hz₂,hy]; unfold supportRead D N; ring
    have hFw : D*longitudinal 0 Z-N*y=r*supportRead 0 p q u+(1-r)*U := by
      change D*(w.2+0*0)-N*y=_
      rw [← hwy,← hp']
      change D*(r*u.2+(1-r)*p.2+0*0)-N*(r*u.1+(1-r)*p.1)=_
      unfold supportRead D N; ring
    apply le_of_mul_le_mul_left ?_ hD
    change D*longitudinal 0 z≤D*longitudinal 0 Z
    nlinarith [congrArg (fun c : ℝ => c*U) hab]
  exact ⟨Z,⟨hZ,fun w hw=>(hz.2 w hw).trans hdom⟩,rfl⟩

theorem below_zero_witness (C : Set P) (hv : Convex ℝ C) (p q : P)
    (hq : q∈C) (hp₁ : 0<p.1) (hq₁ : 0<q.1)
    (hside : ∀ u∈C,0≤u.1) (hs : supportsZero C p q)
    (y : ℝ) (hy₁ : y < -q.1) (z : P) (hz : upperZero C y z) :
    ∃ Z, upperZero C y Z ∧ Z.2=2 := by
  obtain ⟨u,hu,v,hv',a,b,ha,hb,hab,hy,hz₁,hz₂⟩ := join_coordinates C hv y z hz.1
  have hAu := mul_nonneg ha (hside u hu)
  have hAv := mul_nonneg ha (hside v hv')
  have hyv : -y≤v.1 := by nlinarith [congrArg (fun r : ℝ => r*v.1) hab]
  have hden : 0<v.1-q.1 := by linarith
  let r := (-y-q.1)/(v.1-q.1)
  have hr₀ : 0≤r := div_nonneg (by linarith) hden.le
  have hrD : r*(v.1-q.1)=-y-q.1 := by unfold r; field_simp
  have hrb : r≤b := by
    apply le_of_mul_le_mul_right ?_ hden
    rw [hrD]
    nlinarith [mul_nonneg ha hq₁.le,congrArg (fun c : ℝ => c*q.1) hab]
  have hr₁ : r≤1 := by linarith
  let w : P := r • v+(1-r) • q
  have hw : w∈C := hv hv' hq hr₀ (sub_nonneg.mpr hr₁) (by ring)
  have hwy : -w.1=y := by
    change -(r*v.1+(1-r)*q.1)=y
    linarith [hrD]
  let Z : P := (-w.2,2)
  have hZ : Z∈fiber (liftedReflection C 0) y := by
    rw [← hwy]; exact reflected_member C w hw
  have hD : 0<spanHeight p q := add_pos hp₁ hq₁
  have hdom : longitudinal 0 z≤longitudinal 0 Z := by
    let D := spanHeight p q
    let N := slopeNumerator 0 p q
    let U := upperNumerator 0 p q
    have hu' : supportRead 0 p q u≤U := (hs u hu).2
    have hv'' : 2*0*D-U≤supportRead 0 p q v := by simpa [U] using (hs v hv').1
    have hq' : supportRead 0 p q q=2*0*D-U := (source_support_values p q 0).2
    have hgap₁ := mul_nonneg ha (sub_nonneg.mpr hu')
    have hgap₂ := mul_nonneg (sub_nonneg.mpr hrb) (sub_nonneg.mpr hv'')
    have hFz : D*longitudinal 0 z-N*y= a*supportRead 0 p q u+b*(2*0*D-supportRead 0 p q v) := by
      change D*(z.1+0*z.2)-N*y=_
      rw [hz₁,hz₂,hy]; unfold supportRead D N; ring
    have hFw : D*longitudinal 0 Z-N*y=r*(2*0*D-supportRead 0 p q v)+(1-r)*U := by
      change D*(-w.2+0*2)-N*y=_
      rw [← hwy]
      change D*(-(r*v.2+(1-r)*q.2)+0*2)-N*(-(r*v.1+(1-r)*q.1))=_
      simp only [supportRead,D,N] at hq' ⊢
      nlinarith [congrArg (fun c : ℝ => (1-r)*c) hq']
    apply le_of_mul_le_mul_left ?_ hD
    change D*longitudinal 0 z≤D*longitudinal 0 Z
    nlinarith [congrArg (fun c : ℝ => c*U) hab]
  exact ⟨Z,⟨hZ,fun w hw=>(hz.2 w hw).trans hdom⟩,rfl⟩

/-- All exact clipped velocities are recovered from extrema at
zero alone. The chosen points remain available at every later read,
without claiming they are still extrema there. -/
theorem zero_upper_velocity (C : Set P) (hc : IsCompact C) (hv : Convex ℝ C) (p q : P)
    (hp : p∈C) (hq : q∈C) (hp₁ : 0<p.1) (hq₁ : 0<q.1)
    (hside : ∀ u∈C,0≤u.1) (hs : supportsZero C p q)
    (y : ℝ) (hy : (fiber (liftedReflection C 0) y).Nonempty) :
    ∃ z, upperZero C y z ∧ z.2=upperVelocity p q y := by
  by_cases h₀ : y< -q.1
  · obtain ⟨z,hz⟩ := upper_zero_exists C hc hv ⟨p,hp⟩ y hy
    unfold upperVelocity; rw [if_pos h₀]
    exact below_zero_witness C hv p q hq hp₁ hq₁ hside hs y h₀ z hz
  · by_cases h₁ : p.1<y
    · obtain ⟨z,hz⟩ := upper_zero_exists C hc hv ⟨p,hp⟩ y hy
      unfold upperVelocity; rw [if_neg h₀,if_pos h₁]
      exact above_zero_witness C hv p q hp hp₁ hq₁ hside hs y h₁ z hz
    · unfold upperVelocity; rw [if_neg h₀,if_neg h₁]
      exact bridge_zero_witness C hv p q hp hq hp₁ hq₁ hs y (le_of_not_gt h₀) (le_of_not_gt h₁)

/-- The actual width at the old parameter is recovered exactly.
At arbitrary parameter t, the old extremizers still give two
admitted members of the same fiber, even when not extrema. -/
theorem zero_width_witness (C : Set P) (hc : IsCompact C) (hv : Convex ℝ C) (p q : P)
    (hp : p∈C) (hq : q∈C) (hp₁ : 0<p.1) (hq₁ : 0<q.1)
    (hside : ∀ u∈C,0≤u.1) (hs : supportsZero C p q)
    (y : ℝ) (hy : (fiber (liftedReflection C 0) y).Nonempty) :
    ∃ lo∈fiber (liftedReflection C 0) y, ∃ hi∈fiber (liftedReflection C 0) y,
      slice (liftedReflection C 0) 0 y=Icc (longitudinal 0 lo) (longitudinal 0 hi) ∧
      ∀ t : ℝ, longitudinal t hi-longitudinal t lo=
        (longitudinal 0 hi-longitudinal 0 lo)+t*(upperVelocity p q y+upperVelocity p q (-y)-2) := by
  obtain ⟨hi,hhi,hvhi⟩ := zero_upper_velocity C hc hv p q hp hq hp₁ hq₁ hside hs y hy
  have hne : (fiber (liftedReflection C 0) (-y)).Nonempty := by
    obtain ⟨z,hz⟩ := hy
    exact ⟨PolygonSupportVelocity.flip z,flip_member C hv y z hz⟩
  obtain ⟨u,hu,hvhu⟩ := zero_upper_velocity C hc hv p q hp hq hp₁ hq₁ hside hs (-y) hne
  let lo := PolygonSupportVelocity.flip u
  have hlo : lo∈fiber (liftedReflection C 0) y := by simpa [lo] using flip_member C hv (-y) u hu.1
  have hb (z : P) (hz : z∈fiber (liftedReflection C 0) y) :
      longitudinal 0 lo≤longitudinal 0 z ∧ longitudinal 0 z≤longitudinal 0 hi := by
    refine ⟨?_,hhi.2 z hz⟩
    have h := hu.2 (PolygonSupportVelocity.flip z) (flip_member C hv y z hz)
    rw [flip_read] at h
    unfold lo; rw [flip_read]; linarith
  refine ⟨lo,hlo,hi,hhi.1,slice_interval_of_extrema _ (liftedReflection_convex C 0) y 0 lo hi hlo hhi.1 hb,?_⟩
  intro t
  have hvlo : lo.2=2-upperVelocity p q (-y) := by unfold lo PolygonSupportVelocity.flip; rw [hvhu]
  change hi.1+t*hi.2-(lo.1+t*lo.2)=hi.1+0*hi.2-(lo.1+0*lo.2)+_
  rw [hvhi,hvlo]; ring

#print axioms upper_zero_exists
#print axioms zero_line_bound
#print axioms bridge_zero_witness
#print axioms above_zero_witness
#print axioms below_zero_witness
#print axioms zero_upper_velocity
#print axioms zero_width_witness
end SmoothTangentWitness
