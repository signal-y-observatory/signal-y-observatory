import SharedEdgeVertexPair

open Set MeasureTheory
open scoped ENNReal
namespace PolygonSupportVelocity
open ReflectedAreaConvexity ReflectedAreaEquality ReflectedSupportingEdge SharedEdgeVertexPair

/-- All upper extrema at both endpoints are readings of a single
unchanged lifted point. -/
def sharedUpper (C : Set P) (y : ℝ) (z : P) : Prop :=
  z∈fiber (liftedReflection C 0) y ∧
    ∀ w∈fiber (liftedReflection C 0) y,
      longitudinal 0 w≤longitudinal 0 z ∧ longitudinal 1 w≤longitudinal 1 z

/-- Retain an arbitrary convex join witness, including its velocity. -/
theorem join_member (C : Set P) (p q : P) (hp : p∈C) (hq : q∈C)
    (a b : ℝ) (ha : 0≤a) (hb : 0≤b) (hab : a+b=1) :
    (a*p.2-b*q.2,2*b)∈fiber (liftedReflection C 0) (a*p.1-b*q.1) := by
  have h₁ : fixedLift p∈liftedReflection C 0 :=
    subset_convexHull ℝ _ (Or.inl ⟨p,hp,rfl⟩)
  have h₂ : reflectedLift 0 q∈liftedReflection C 0 :=
    subset_convexHull ℝ _ (Or.inr ⟨q,hq,rfl⟩)
  have hh := liftedReflection_convex C 0 h₁ h₂ ha hb hab
  change (a*p.1-b*q.1,(a*p.2-b*q.2,2*b))∈liftedReflection C 0
  convert hh using 1
  apply Prod.ext
  · change _=a*p.1+b*(2*0-q.1); ring
  · apply Prod.ext
    · change _=a*p.2+b*(2*0-q.2); ring
    · change _=a*0+b*2; ring

theorem fixed_member (C : Set P) (p : P) (hp : p∈C) :
    (p.2,0)∈fiber (liftedReflection C 0) p.1 := by
  change fixedLift p∈liftedReflection C 0
  exact subset_convexHull ℝ _ (Or.inl ⟨p,hp,rfl⟩)

theorem reflected_member (C : Set P) (q : P) (hq : q∈C) :
    (-q.2,2)∈fiber (liftedReflection C 0) (-q.1) := by
  change (-q.1,(-q.2,2))∈liftedReflection C 0
  apply subset_convexHull ℝ _
  exact Or.inr ⟨q,hq,by change (2*0-q.1,(2*0-q.2,2))=_; simp⟩

/-- A supporting pair of original points gives one upper line for
the original and reflected pieces, at every anchor parameter. -/
theorem upper_line_bound (C : Set P) (hv : Convex ℝ C) (p q : P)
    (hs : pairSupports C p q) (t : ℝ) (ht : t=0 ∨ t=1)
    (y : ℝ) (z : P) (hz : z∈fiber (liftedReflection C 0) y) :
    spanHeight p q*longitudinal t z-slopeNumerator t p q*y≤upperNumerator t p q := by
  obtain ⟨u,hu,v,hv',a,b,ha,hb,hab,hy,hz₁,hz₂⟩ := join_coordinates C hv y z hz
  have hu' := (hs t (by simpa using ht) u hu).2
  have hv'' := (hs t (by simpa using ht) v hv').1
  have h₁ := mul_le_mul_of_nonneg_left hu' ha
  have h₂ := mul_le_mul_of_nonneg_left hv'' hb
  change spanHeight p q*(z.1+t*z.2)-slopeNumerator t p q*y≤_
  rw [hy,hz₁,hz₂]
  unfold supportRead at h₁ h₂
  nlinarith [congrArg (fun c : ℝ => c*upperNumerator t p q) hab]

/-- In the bridge interval the actual supporting pair supplies the
same upper witness at both endpoints, with exact reflected weight. -/
theorem bridge_upper_velocity (C : Set P) (hv : Convex ℝ C) (p q : P)
    (hp : p∈C) (hq : q∈C) (hp₁ : 0<p.1) (hq₁ : 0<q.1)
    (hs : pairSupports C p q) (y : ℝ) (hy₀ : -q.1≤y) (hy₁ : y≤p.1)
    (z : P) (hz : sharedUpper C y z) :
    z.2=2*(p.1-y)/(p.1+q.1) := by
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
  have hline (t : ℝ) : D*longitudinal t w-slopeNumerator t p q*y=upperNumerator t p q := by
    change D*(a*p.2-b*q.2+t*(2*b))-slopeNumerator t p q*y=_
    have hpval := (source_support_values p q t).1
    have hqval := (source_support_values p q t).2
    unfold D supportRead at *
    nlinarith [congrArg (fun c : ℝ => a*c) hpval,
      congrArg (fun c : ℝ => b*c) hqval,
      congrArg (fun c : ℝ => c*upperNumerator t p q) hab,
      congrArg (fun c : ℝ => c*slopeNumerator t p q) hy]
  have heq₀ : longitudinal 0 z=longitudinal 0 w := by
    apply le_antisymm _ (hz.2 w hw).1
    have hf := upper_line_bound C hv p q hs 0 (Or.inl rfl) y z hz.1
    have he := hline 0
    apply le_of_mul_le_mul_left ?_ hD
    change D*longitudinal 0 z≤D*longitudinal 0 w
    unfold D at *; linarith
  have heq₁ : longitudinal 1 z=longitudinal 1 w := by
    apply le_antisymm _ (hz.2 w hw).2
    have hf := upper_line_bound C hv p q hs 1 (Or.inr rfl) y z hz.1
    have he := hline 1
    apply le_of_mul_le_mul_left ?_ hD
    change D*longitudinal 1 z≤D*longitudinal 1 w
    unfold D at *; linarith
  change z.1+0*z.2=w.1+0*w.2 at heq₀
  change z.1+1*z.2=w.1+1*w.2 at heq₁
  have he : z.2=2*b := by change _ = w.2; linarith
  rw [he]
  unfold b D spanHeight; ring

#print axioms join_member
#print axioms fixed_member
#print axioms reflected_member
#print axioms upper_line_bound
#print axioms bridge_upper_velocity

/-- Above the original bridge endpoint, an upper witness at both
parameters can be recovered entirely from the fixed copy. -/
theorem above_bridge_velocity (C : Set P) (hv : Convex ℝ C) (p q : P)
    (hp : p∈C) (hp₁ : 0<p.1) (hq₁ : 0<q.1)
    (hside : ∀ u∈C,0≤u.1) (hs : pairSupports C p q)
    (y : ℝ) (hy₁ : p.1<y) (z : P) (hz : sharedUpper C y z) :
    z.2=0 := by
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
  have hdom (t : ℝ) (ht : t=0 ∨ t=1) : longitudinal t z≤longitudinal t Z := by
    let D := spanHeight p q
    let N := slopeNumerator t p q
    let U := upperNumerator t p q
    have hu' : supportRead t p q u≤U := (hs t (by simpa using ht) u hu).2
    have hv'' : 2*t*D-U≤supportRead t p q v := (hs t (by simpa using ht) v hv').1
    have hp' : supportRead t p q p=U := (source_support_values p q t).1
    have hgap₁ := mul_nonneg (sub_nonneg.mpr hra) (sub_nonneg.mpr hu')
    have hgap₂ := mul_nonneg hb (sub_nonneg.mpr hv'')
    have hFz : D*longitudinal t z-N*y= a*supportRead t p q u+b*(2*t*D-supportRead t p q v) := by
      change D*(z.1+t*z.2)-N*y=_
      rw [hz₁,hz₂,hy]; unfold supportRead D N; ring
    have hFw : D*longitudinal t Z-N*y=r*supportRead t p q u+(1-r)*U := by
      change D*(w.2+t*0)-N*y=_
      rw [← hwy,← hp']
      change D*(r*u.2+(1-r)*p.2+t*0)-N*(r*u.1+(1-r)*p.1)=_
      unfold supportRead D N; ring
    apply le_of_mul_le_mul_left ?_ hD
    change D*longitudinal t z≤D*longitudinal t Z
    nlinarith [congrArg (fun c : ℝ => c*U) hab]
  have e₀ := le_antisymm (hdom 0 (Or.inl rfl)) (hz.2 Z hZ).1
  have e₁ := le_antisymm (hdom 1 (Or.inr rfl)) (hz.2 Z hZ).2
  change z.1+0*z.2=w.2+0*0 at e₀
  change z.1+1*z.2=w.2+1*0 at e₁
  linarith

/-- Below the reflected bridge endpoint, the recovered upper witness
moves with the reflected copy only. -/
theorem below_bridge_velocity (C : Set P) (hv : Convex ℝ C) (p q : P)
    (hq : q∈C) (hp₁ : 0<p.1) (hq₁ : 0<q.1)
    (hside : ∀ u∈C,0≤u.1) (hs : pairSupports C p q)
    (y : ℝ) (hy₁ : y < -q.1) (z : P) (hz : sharedUpper C y z) :
    z.2=2 := by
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
  have hdom (t : ℝ) (ht : t=0 ∨ t=1) : longitudinal t z≤longitudinal t Z := by
    let D := spanHeight p q
    let N := slopeNumerator t p q
    let U := upperNumerator t p q
    have hu' : supportRead t p q u≤U := (hs t (by simpa using ht) u hu).2
    have hv'' : 2*t*D-U≤supportRead t p q v := (hs t (by simpa using ht) v hv').1
    have hq' : supportRead t p q q=2*t*D-U := (source_support_values p q t).2
    have hgap₁ := mul_nonneg ha (sub_nonneg.mpr hu')
    have hgap₂ := mul_nonneg (sub_nonneg.mpr hrb) (sub_nonneg.mpr hv'')
    have hFz : D*longitudinal t z-N*y= a*supportRead t p q u+b*(2*t*D-supportRead t p q v) := by
      change D*(z.1+t*z.2)-N*y=_
      rw [hz₁,hz₂,hy]; unfold supportRead D N; ring
    have hFw : D*longitudinal t Z-N*y=r*(2*t*D-supportRead t p q v)+(1-r)*U := by
      change D*(-w.2+t*2)-N*y=_
      rw [← hwy]
      change D*(-(r*v.2+(1-r)*q.2)+t*2)-N*(-(r*v.1+(1-r)*q.1))=_
      simp only [supportRead,D,N] at hq' ⊢
      nlinarith [congrArg (fun c : ℝ => (1-r)*c) hq']
    apply le_of_mul_le_mul_left ?_ hD
    change D*longitudinal t z≤D*longitudinal t Z
    nlinarith [congrArg (fun c : ℝ => c*U) hab]
  have e₀ := le_antisymm (hdom 0 (Or.inl rfl)) (hz.2 Z hZ).1
  have e₁ := le_antisymm (hdom 1 (Or.inr rfl)) (hz.2 Z hZ).2
  change z.1+0*z.2= -w.2+0*2 at e₀
  change z.1+1*z.2= -w.2+1*2 at e₁
  linarith

/-- The upper recovery velocity is an exact clipped affine function
of transverse height on the entire carrier. -/
noncomputable def upperVelocity (p q : P) (y : ℝ) : ℝ :=
  if y< -q.1 then 2 else if p.1<y then 0 else 2*(p.1-y)/(p.1+q.1)

theorem exact_upper_velocity (C : Set P) (hv : Convex ℝ C) (p q : P)
    (hp : p∈C) (hq : q∈C) (hp₁ : 0<p.1) (hq₁ : 0<q.1)
    (hside : ∀ u∈C,0≤u.1) (hs : pairSupports C p q)
    (y : ℝ) (z : P) (hz : sharedUpper C y z) :
    z.2=upperVelocity p q y := by
  unfold upperVelocity
  split
  · exact below_bridge_velocity C hv p q hq hp₁ hq₁ hside hs y ‹_› z hz
  · split
    · exact above_bridge_velocity C hv p q hp hp₁ hq₁ hside hs y ‹_› z hz
    · exact bridge_upper_velocity C hv p q hp hq hp₁ hq₁ hs y (le_of_not_gt ‹_›) (le_of_not_gt ‹_›) z hz

#print axioms above_bridge_velocity
#print axioms below_bridge_velocity
#print axioms exact_upper_velocity


/-- Reflection is an involution of the lifted fiber, exchanging
height y with -y and velocity b with 2-b. -/
def flip (z : P) : P := (-z.1,2-z.2)

theorem flip_flip (z : P) : flip (flip z)=z := by
  apply Prod.ext <;> simp [flip]

theorem flip_member (C : Set P) (hv : Convex ℝ C) (y : ℝ) (z : P)
    (hz : z∈fiber (liftedReflection C 0) y) :
    flip z∈fiber (liftedReflection C 0) (-y) := by
  obtain ⟨u,hu,v,hv',a,b,ha,hb,hab,hy,hz₁,hz₂⟩ := join_coordinates C hv y z hz
  have h := join_member C v u hv' hu b a hb ha (by linarith)
  have he : flip z=(b*v.2-a*u.2,2*a) := by
    apply Prod.ext
    · change -z.1=_; rw [hz₁]; ring
    · change 2-z.2=_; rw [hz₂]; linarith
  rw [he,hy]
  convert h using 2; ring

theorem flip_read (t : ℝ) (z : P) : longitudinal t (flip z)=2*t-longitudinal t z := by
  change -z.1+t*(2-z.2)=2*t-(z.1+t*z.2)
  ring

/-- A simultaneous lower witness is the reflected upper witness at
the opposite height. The signed width change is the sum of the two
upper velocities minus two. -/
theorem exact_width_change (C : Set P) (hv : Convex ℝ C) (p q : P)
    (hp : p∈C) (hq : q∈C) (hp₁ : 0<p.1) (hq₁ : 0<q.1)
    (hside : ∀ u∈C,0≤u.1) (hs : pairSupports C p q)
    (y : ℝ) (lo hi : P)
    (hl : lo∈fiber (liftedReflection C 0) y)
    (hh : hi∈fiber (liftedReflection C 0) y)
    (h : ∀ z∈fiber (liftedReflection C 0) y,
      longitudinal 0 lo≤longitudinal 0 z ∧ longitudinal 0 z≤longitudinal 0 hi ∧
      longitudinal 1 lo≤longitudinal 1 z ∧ longitudinal 1 z≤longitudinal 1 hi) :
    (longitudinal 1 hi-longitudinal 1 lo)-(longitudinal 0 hi-longitudinal 0 lo)=
      upperVelocity p q y+upperVelocity p q (-y)-2 := by
  have hu : sharedUpper C y hi := ⟨hh,fun z hz=>⟨(h z hz).2.1,(h z hz).2.2.2⟩⟩
  have hd : sharedUpper C (-y) (flip lo) := by
    refine ⟨flip_member C hv y lo hl,?_⟩
    intro z hz
    have he := flip_member C hv (-y) z hz
    rw [neg_neg] at he
    have he₀ := (h (flip z) he).1
    have he₁ := (h (flip z) he).2.2.1
    rw [flip_read] at he₀ he₁
    rw [flip_read,flip_read]
    exact ⟨by linarith,by linarith⟩
  have h₁ := exact_upper_velocity C hv p q hp hq hp₁ hq₁ hside hs y hi hu
  have h₂ := exact_upper_velocity C hv p q hp hq hp₁ hq₁ hside hs (-y) (flip lo) hd
  change 2-lo.2=_ at h₂
  change (hi.1+1*hi.2-(lo.1+1*lo.2))-(hi.1+0*hi.2-(lo.1+0*lo.2))=_
  linarith

/-- For a taller fixed support site, every slice width is
nondecreasing and widths strictly increase near the central slice. -/
theorem width_sign (p q : P) (hp : 0<p.1) (hq : 0<q.1) (h : q.1≤p.1) (y : ℝ) :
    0≤upperVelocity p q y+upperVelocity p q (-y)-2 := by
  have hD : 0<p.1+q.1 := by linarith
  have hpos (x : ℝ) (hx : 0≤x) : 0≤upperVelocity p q x+upperVelocity p q (-x)-2 := by
    unfold upperVelocity
    rw [if_neg (by linarith : ¬ x < -q.1)]
    by_cases ha : p.1<x
    · rw [if_pos ha,if_pos (by linarith : -x < -q.1)]
      norm_num
    · rw [if_neg ha]
      by_cases hb : -x < -q.1
      · rw [if_pos hb]
        have he : 0≤2*(p.1-x)/(p.1+q.1) := div_nonneg (by linarith) hD.le
        linarith
      · rw [if_neg hb,if_neg (by linarith : ¬ p.1 < -x)]
        have he : 0≤2*(p.1-q.1)/(p.1+q.1) := div_nonneg (by linarith) hD.le
        have eq : 2*(p.1-x)/(p.1+q.1)+2*(p.1- -x)/(p.1+q.1)-2=2*(p.1-q.1)/(p.1+q.1) := by
          field_simp; ring
        rwa [eq]
  by_cases hy : 0≤y
  · exact hpos y hy
  · have hh := hpos (-y) (by linarith)
    rw [neg_neg,add_comm] at hh
    exact hh

theorem width_center (p q : P) (hp : 0<p.1) (hq : 0<q.1) (y : ℝ)
    (hy : |y|≤min p.1 q.1) :
    upperVelocity p q y+upperVelocity p q (-y)-2=2*(p.1-q.1)/(p.1+q.1) := by
  have hh := abs_le.mp hy
  have h₀ := min_le_left p.1 q.1
  have h₁ := min_le_right p.1 q.1
  unfold upperVelocity
  rw [if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith)]
  field_simp
  ring

#print axioms flip_flip
#print axioms flip_member
#print axioms flip_read
#print axioms exact_width_change
#print axioms width_sign
#print axioms width_center


theorem velocity_swap (p q : P) (hp : 0<p.1) (hq : 0<q.1) (y : ℝ) :
    upperVelocity q p (-y)=2-upperVelocity p q y := by
  unfold upperVelocity
  by_cases h₀ : y< -q.1
  · rw [if_pos h₀,if_neg (by linarith : ¬ -y < -p.1),if_pos (by linarith : q.1 < -y)]
    norm_num
  · rw [if_neg h₀]
    by_cases h₁ : p.1<y
    · rw [if_pos h₁,if_pos (by linarith : -y < -p.1)]
      norm_num
    · rw [if_neg h₁,if_neg (by linarith : ¬ -y < -p.1),if_neg (by linarith : ¬ q.1 < -y)]
      have hd : 0<p.1+q.1 := by linarith
      rw [add_comm q.1 p.1]
      field_simp
      ring

theorem width_sign_reverse (p q : P) (hp : 0<p.1) (hq : 0<q.1) (h : p.1≤q.1) (y : ℝ) :
    upperVelocity p q y+upperVelocity p q (-y)-2≤0 := by
  have h₁ := width_sign q p hq hp h (-y)
  rw [velocity_swap p q hp hq y,neg_neg,show upperVelocity q p y=2-upperVelocity p q (-y) by simpa using velocity_swap p q hp hq (-y)] at h₁
  linarith

theorem bridge_nonempty (C : Set P) (p q : P) (hp : p∈C) (hq : q∈C)
    (hp₁ : 0<p.1) (hq₁ : 0<q.1) (y : ℝ) (hy₀ : -q.1≤y) (hy₁ : y≤p.1) :
    (fiber (liftedReflection C 0) y).Nonempty := by
  let D := p.1+q.1
  have hD : 0<D := by unfold D; linarith
  let b := (p.1-y)/D
  let a := 1-b
  have hb : 0≤b := div_nonneg (by linarith) hD.le
  have hb₁ : b≤1 := (div_le_iff₀ hD).mpr (by unfold D; linarith)
  have ha : 0≤a := sub_nonneg.mpr hb₁
  have hab : a+b=1 := by unfold a; ring
  have hbD : b*D=p.1-y := by unfold b; field_simp
  have hy : a*p.1-b*q.1=y := by unfold a D at *; nlinarith
  rw [← hy]
  exact ⟨_,join_member C p q hp hq a b ha hb hab⟩

/-- Equal endpoint areas and simultaneous extremizers force the
original supporting sites to have equal transverse height. -/
theorem equal_area_equal_height (C : Set P) (hc : IsCompact C) (hv : Convex ℝ C)
    (p q : P) (hp : p∈C) (hq : q∈C) (hp₁ : 0<p.1) (hq₁ : 0<q.1)
    (hside : ∀ u∈C,0≤u.1) (hs : pairSupports C p q)
    (hshared : ∀ y, shared (liftedReflection C 0) y 0 1)
    (harea : volume (reflectedHull C 0 0)=volume (reflectedHull C 0 1)) : p.1=q.1 := by
  let S := liftedReflection C 0
  have hSc : IsCompact S := liftedReflection_compact C 0 hc hv ⟨p,hp⟩
  have hSv : Convex ℝ S := liftedReflection_convex C 0
  let f (y : ℝ) := volume (slice S 0 y)
  let g (y : ℝ) := volume (slice S 1 y)
  have hInt : (∫⁻ y, f y)=(∫⁻ y, g y) := by
    unfold f g; rw [← shadow_fubini S hSc,← shadow_fubini S hSc]
    unfold S; simpa only [exact_reflected_shadow] using harea
  have hf : (∫⁻ y, f y)≠⊤ := by unfold f; rw [← shadow_fubini S hSc]; exact (shadow_compact S hSc _).measure_lt_top.ne
  have hg : (∫⁻ y, g y)≠⊤ := by rw [← hInt]; exact hf
  have hread (y : ℝ) (hne : (fiber S y).Nonempty) :
      ∃ l u : ℝ, 0≤l ∧ 0≤u ∧ f y=ENNReal.ofReal l ∧ g y=ENNReal.ofReal u ∧
      u-l=upperVelocity p q y+upperVelocity p q (-y)-2 := by
    obtain ⟨lo,hl,hi,hh,h⟩ := hshared y hne
    refine ⟨longitudinal 0 hi-longitudinal 0 lo,longitudinal 1 hi-longitudinal 1 lo,
      sub_nonneg.mpr (h hi hh).1,sub_nonneg.mpr (h hi hh).2.2.1,?_,?_,?_⟩
    · unfold f
      rw [slice_interval_of_extrema S hSv y 0 lo hi hl hh (fun z hz=>⟨(h z hz).1,(h z hz).2.1⟩),Real.volume_Icc]
    · unfold g
      rw [slice_interval_of_extrema S hSv y 1 lo hi hl hh (fun z hz=>⟨(h z hz).2.2.1,(h z hz).2.2.2⟩),Real.volume_Icc]
    · exact exact_width_change C hv p q hp hq hp₁ hq₁ hside hs y lo hi hl hh h
  have hempty (y : ℝ) (hne : ¬(fiber S y).Nonempty) : f y=g y := by
    have he := Set.not_nonempty_iff_eq_empty.mp hne
    simp [f,g,exact_slice,he]
  have hAE : f =ᵐ[volume] g := by
    rcases le_total q.1 p.1 with hle|hle
    · have hfg : f ≤ᵐ[volume] g := Filter.Eventually.of_forall (fun y=> by
        by_cases hne : (fiber S y).Nonempty
        · obtain ⟨l,u,hl,hu,he₁,he₂,he₃⟩ := hread y hne
          rw [he₁,he₂]
          exact ENNReal.ofReal_le_ofReal (by linarith [width_sign p q hp₁ hq₁ hle y])
        · exact le_of_eq (hempty y hne))
      exact ae_eq_of_ae_le_of_lintegral_le hfg hf (slice_measurable S hSc 1).aemeasurable hInt.symm.le
    · have hgf : g ≤ᵐ[volume] f := Filter.Eventually.of_forall (fun y=> by
        by_cases hne : (fiber S y).Nonempty
        · obtain ⟨l,u,hl,hu,he₁,he₂,he₃⟩ := hread y hne
          rw [he₁,he₂]
          exact ENNReal.ofReal_le_ofReal (by linarith [width_sign_reverse p q hp₁ hq₁ hle y])
        · exact le_of_eq (hempty y hne).symm)
      exact (ae_eq_of_ae_le_of_lintegral_le hgf hg (slice_measurable S hSc 0).aemeasurable hInt.le).symm
  by_contra hne
  let d := min p.1 q.1
  have hd : 0<d := lt_min hp₁ hq₁
  have hnon (y : ℝ) (hy : y∈Ioo (-d) d) : f y≠g y := by
    have hy' : |y|≤d := abs_le.mpr ⟨hy.1.le,hy.2.le⟩
    have h₀ := min_le_left p.1 q.1
    have h₁ := min_le_right p.1 q.1
    have hne' : (fiber S y).Nonempty := bridge_nonempty C p q hp hq hp₁ hq₁ y
      (by unfold d at hy; linarith [hy.1]) (by unfold d at hy; linarith [hy.2])
    obtain ⟨l,u,hl,hu,he₁,he₂,he₃⟩ := hread y hne'
    rw [he₁,he₂]
    intro he
    have hlu : l=u := by simpa [ENNReal.toReal_ofReal hl,ENNReal.toReal_ofReal hu] using congrArg ENNReal.toReal he
    rw [hlu,sub_self,width_center p q hp₁ hq₁ y hy'] at he₃
    have hd' : p.1+q.1≠0 := by linarith
    field_simp [hd'] at he₃
    exact hne (by linarith)
  have hnull : volume (Ioo (-d) d)=0 := by
    apply le_antisymm _ zero_le
    exact le_trans (measure_mono (fun y hy => hnon y hy)) (le_of_eq (ae_iff.mp hAE))
  rw [Real.volume_Ioo,ENNReal.ofReal_eq_zero] at hnull
  linarith

#print axioms velocity_swap
#print axioms width_sign_reverse
#print axioms bridge_nonempty
#print axioms equal_area_equal_height

end PolygonSupportVelocity
