import ReflectedSupportingEdge

open Set MeasureTheory
open scoped ENNReal
namespace SharedEdgeVertexPair
open ReflectedAreaConvexity ReflectedAreaEquality ReflectedSupportingEdge

/-- Keep the original point pair, its normalized weights, and the
balanced transverse height. -/
theorem join_zero_member (C : Set P) (p q : P) (hp : p∈C) (hq : q∈C)
    (a b : ℝ) (ha : 0≤a) (hb : 0≤b) (hab : a+b=1)
    (hbal : a*p.1=b*q.1) :
    (a*p.2-b*q.2,2*b) ∈ fiber (liftedReflection C 0) 0 := by
  have h₁ : fixedLift p∈liftedReflection C 0 :=
    subset_convexHull ℝ _ (Or.inl ⟨p,hp,rfl⟩)
  have h₂ : reflectedLift 0 q∈liftedReflection C 0 :=
    subset_convexHull ℝ _ (Or.inr ⟨q,hq,rfl⟩)
  have hh := liftedReflection_convex C 0 h₁ h₂ ha hb hab
  have he : a • fixedLift p+b • reflectedLift 0 q =
      (0,(a*p.2-b*q.2,2*b)) := by
    apply Prod.ext
    · change a*p.1+b*(2*0-q.1)=0
      linarith
    · apply Prod.ext
      · change a*p.2+b*(2*0-q.2)=a*p.2-b*q.2
        ring
      · change a*0+b*2=2*b
        ring
  change (0,(a*p.2-b*q.2,2*b))∈liftedReflection C 0
  rwa [he] at hh

def spanHeight (p q : P) : ℝ := p.1+q.1
def slopeNumerator (t : ℝ) (p q : P) : ℝ := p.2+q.2-2*t
def upperNumerator (t : ℝ) (p q : P) : ℝ :=
  q.1*p.2-p.1*q.2+2*t*p.1
def supportRead (t : ℝ) (p q z : P) : ℝ :=
  spanHeight p q*z.2-slopeNumerator t p q*z.1

/-- A balanced reading can be expressed without dividing away any
witness. The two opposite source heights give the common denominator. -/
theorem balanced_numerator (p q : P) (a b t : ℝ)
    (hab : a+b=1) (hbal : a*p.1=b*q.1) :
    spanHeight p q * longitudinal t (a*p.2-b*q.2,2*b) =
      upperNumerator t p q := by
  have ha : a*(p.1+q.1)=q.1 := by nlinarith [congrArg (fun z : ℝ => z*q.1) hab]
  have hb : b*(p.1+q.1)=p.1 := by nlinarith [congrArg (fun z : ℝ => z*p.1) hab]
  change (p.1+q.1)*(a*p.2-b*q.2+t*(2*b))=_
  calc
    _ = (a*(p.1+q.1))*p.2-(b*(p.1+q.1))*q.2+2*t*(b*(p.1+q.1)) := by ring
    _ = _ := by rw [ha,hb]; rfl

theorem balanced_weights (p q : P) (hp : 0≤p.1) (hq : 0≤q.1)
    (hD : 0<spanHeight p q) :
    ∃ a b : ℝ, 0≤a ∧ 0≤b ∧ a+b=1 ∧ a*p.1=b*q.1 := by
  refine ⟨q.1/spanHeight p q,p.1/spanHeight p q,
    div_nonneg hq hD.le,div_nonneg hp hD.le,?_,?_⟩
  · rw [← add_div,add_comm q.1 p.1]
    exact div_self (ne_of_gt hD)
  · field_simp [ne_of_gt hD]

/-- The original supporting lines through the two points use the same
slope. Their longitudinal readings differ by the two reflected offsets. -/
theorem source_support_values (p q : P) (t : ℝ) :
    supportRead t p q p=upperNumerator t p q ∧
    supportRead t p q q=2*t*spanHeight p q-upperNumerator t p q := by
  constructor <;> unfold supportRead spanHeight slopeNumerator upperNumerator <;> ring

theorem upper_cross_identity (p q z : P) (t : ℝ) :
    upperNumerator t z q*spanHeight p q-upperNumerator t p q*spanHeight z q =
      q.1*(supportRead t p q z-upperNumerator t p q) := by
  unfold upperNumerator supportRead spanHeight slopeNumerator
  ring

theorem lower_cross_identity (p q z : P) (t : ℝ) :
    upperNumerator t p z*spanHeight p q-upperNumerator t p q*spanHeight p z =
      p.1*(2*t*spanHeight p q-upperNumerator t p q-supportRead t p q z) := by
  unfold upperNumerator supportRead spanHeight slopeNumerator
  ring

/-- Replacing either original point by any other point in the SAME body
cannot improve the maximum. This forces the two actual supporting
lines, with their slope retained, rather than merely a large reading. -/
theorem maximal_pair_support (C : Set P) (p q : P) (hp : p∈C) (hq : q∈C)
    (hside : ∀ z∈C, 0≤z.1) (hp' : 0<p.1) (hq' : 0<q.1)
    (a b t : ℝ) (_ha : 0≤a) (_hb : 0≤b) (hab : a+b=1)
    (hbal : a*p.1=b*q.1)
    (hmax : ∀ z∈fiber (liftedReflection C 0) 0,
      longitudinal t z≤longitudinal t (a*p.2-b*q.2,2*b)) :
    ∀ z∈C, 2*t*spanHeight p q-upperNumerator t p q≤supportRead t p q z ∧
      supportRead t p q z≤upperNumerator t p q := by
  intro z hz
  have hD : 0<spanHeight p q := add_pos hp' hq'
  have hD₁ : 0<spanHeight z q := add_pos_of_nonneg_of_pos (hside z hz) hq'
  have hD₂ : 0<spanHeight p z := add_pos_of_pos_of_nonneg hp' (hside z hz)
  have hread := balanced_numerator p q a b t hab hbal
  have hcross (r s : P) (hr : r∈C) (hs : s∈C) (hDs : 0<spanHeight r s) :
      upperNumerator t r s*spanHeight p q ≤ upperNumerator t p q*spanHeight r s := by
    obtain ⟨u,v,hu,hv,huv,hbalance⟩ :=
      balanced_weights r s (hside r hr) (hside s hs) hDs
    have hm := hmax _ (join_zero_member C r s hr hs u v hu hv huv hbalance)
    have hw := balanced_numerator r s u v t huv hbalance
    calc
      _ = spanHeight r s*longitudinal t (u*r.2-v*s.2,2*v)*spanHeight p q := by rw [hw]
      _ ≤ spanHeight r s*longitudinal t (a*p.2-b*q.2,2*b)*spanHeight p q :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hDs.le) hD.le
      _ = _ := by rw [← hread]; ring
  have hu := hcross z q hz hq hD₁
  have hl := hcross p z hp hz hD₂
  have h₁ : q.1*(supportRead t p q z-upperNumerator t p q)≤0 := by
    rw [← upper_cross_identity]; linarith
  have h₂ : p.1*(2*t*spanHeight p q-upperNumerator t p q-supportRead t p q z)≤0 := by
    rw [← lower_cross_identity]; linarith
  constructor
  · have hx : 2*t*spanHeight p q-upperNumerator t p q-supportRead t p q z≤0 :=
      nonpos_of_mul_nonpos_right h₂ hp'
    linarith
  · have hx : supportRead t p q z-upperNumerator t p q≤0 :=
      nonpos_of_mul_nonpos_right h₁ hq'
    linarith

/-- The shared maximum must involve two original points strictly above
the exposed anchor edge. Keep the maximum itself in the conclusion. -/
theorem common_max_pair (C : Set P) (hv : Convex ℝ C)
    (hside : ∀ p∈C, 0≤p.1)
    (hzero : ∀ p∈C, p.1=0 → 0≤p.2 ∧ p.2≤1)
    (hA : (0,0)∈C) (hB : (0,1)∈C)
    (hs : shared (liftedReflection C 0) 0 0 1) :
    ∃ p∈C, ∃ q∈C, ∃ a b : ℝ, 0<a ∧ 0<b ∧ a+b=1 ∧
      0<p.1 ∧ 0<q.1 ∧ a*p.1=b*q.1 ∧
      ∀ z∈fiber (liftedReflection C 0) 0,
      longitudinal 0 z≤longitudinal 0 (a*p.2-b*q.2,2*b) ∧
      longitudinal 1 z≤longitudinal 1 (a*p.2-b*q.2,2*b) := by
  have hB' := fixed_edge_member C hB
  have hA' := reflected_edge_member C hA
  obtain ⟨lo,hlo,hi,hhi,hbounds⟩ := hs ⟨_,hB'⟩
  have h1 := (hbounds _ hB').2.1
  have h2 := (hbounds _ hA').2.2.2
  change 1+0*0 ≤ hi.1+0*hi.2 at h1
  change -0+1*2 ≤ hi.1+1*hi.2 at h2
  obtain ⟨p,hp,q,hq,a,b,ha,hb,hab,hy,hu,hw⟩ := join_coordinates C hv 0 hi hhi
  have hu1 : 1≤a*p.2-b*q.2 := by linarith
  have hu2 : 2≤a*p.2-b*q.2+2*b := by linarith
  have ha' : 0<a := by
    by_contra! hn
    have ha0 : a=0 := le_antisymm hn ha
    have hb1 : b=1 := by linarith
    have hq0 : q.1=0 := by rw [ha0,hb1] at hy; linarith
    have hq2 := (hzero q hq hq0).1
    rw [ha0,hb1] at hu1
    linarith
  have hb' : 0<b := by
    by_contra! hn
    have hb0 : b=0 := le_antisymm hn hb
    have ha1 : a=1 := by linarith
    have hp0 : p.1=0 := by rw [ha1,hb0] at hy; linarith
    have hp2 := (hzero p hp hp0).2
    rw [ha1,hb0] at hu2
    linarith
  have hp' : 0<p.1 := by
    by_contra! hn
    have hp0 : p.1=0 := le_antisymm hn (hside p hp)
    have hq0 : q.1=0 := by
      rw [hp0] at hy
      have h := mul_eq_zero.mp (show b*q.1=0 by linarith)
      exact h.resolve_left (ne_of_gt hb')
    have hp2 := mul_le_mul_of_nonneg_left (hzero p hp hp0).2 ha
    have hq2 := mul_nonneg hb (hzero q hq hq0).1
    linarith
  have hq' : 0<q.1 := by
    by_contra! hn
    have hq0 := le_antisymm hn (hside q hq)
    rw [hq0] at hy
    have h := mul_pos ha' hp'
    linarith
  refine ⟨p,hp,q,hq,a,b,ha',hb',hab,hp',hq',by linarith,?_⟩
  intro z hz
  have he : hi=(a*p.2-b*q.2,2*b) := Prod.ext hu hw
  exact ⟨he ▸ (hbounds z hz).2.1,he ▸ (hbounds z hz).2.2.2⟩

def pairSupports (C : Set P) (p q : P) : Prop :=
  ∀ t∈({0,1}:Set ℝ), ∀ z∈C,
    2*t*spanHeight p q-upperNumerator t p q≤supportRead t p q z ∧
      supportRead t p q z≤upperNumerator t p q

theorem shared_support_pair (C : Set P) (hv : Convex ℝ C)
    (hside : ∀ p∈C, 0≤p.1)
    (hzero : ∀ p∈C, p.1=0 → 0≤p.2 ∧ p.2≤1)
    (hA : (0,0)∈C) (hB : (0,1)∈C)
    (hs : shared (liftedReflection C 0) 0 0 1) :
    ∃ p∈C, ∃ q∈C, 0<p.1 ∧ 0<q.1 ∧ pairSupports C p q := by
  obtain ⟨p,hp,q,hq,a,b,ha,hb,hab,hp',hq',hbal,hmax⟩ :=
    common_max_pair C hv hside hzero hA hB hs
  refine ⟨p,hp,q,hq,hp',hq',?_⟩
  intro t ht
  simp only [mem_insert_iff,mem_singleton_iff] at ht
  rcases ht with rfl|rfl
  · exact maximal_pair_support C p q hp hq hside hp' hq' a b 0 ha.le hb.le hab hbal
      (fun z hz => (hmax z hz).1)
  · exact maximal_pair_support C p q hp hq hside hp' hq' a b 1 ha.le hb.le hab hbal
      (fun z hz => (hmax z hz).2)

/-- Conversely, the two support lines bound every actual lifted point
at height zero. No additional points can improve the reading. -/
theorem support_bounds_fiber (C : Set P) (hv : Convex ℝ C) (p q : P) (t : ℝ)
    (hs : ∀ z∈C, 2*t*spanHeight p q-upperNumerator t p q≤supportRead t p q z ∧
      supportRead t p q z≤upperNumerator t p q) :
    ∀ z∈fiber (liftedReflection C 0) 0,
      2*t*spanHeight p q-upperNumerator t p q≤spanHeight p q*longitudinal t z ∧
      spanHeight p q*longitudinal t z≤upperNumerator t p q := by
  intro z hz
  obtain ⟨r,hr,s,hs',a,b,ha,hb,hab,hy,hu,hw⟩ := join_coordinates C hv 0 z hz
  have hbal : a*r.1=b*s.1 := by linarith
  have hval : spanHeight p q*longitudinal t z =
      a*supportRead t p q r-b*supportRead t p q s+2*t*b*spanHeight p q := by
    change spanHeight p q*(z.1+t*z.2)=_
    rw [hu,hw]
    unfold supportRead
    have hk := congrArg (fun k : ℝ => slopeNumerator t p q*k) hbal
    linear_combination hk
  have hr' := hs r hr
  have hs'' := hs s hs'
  have hsum := congrArg (fun k : ℝ => k*upperNumerator t p q) hab
  have hsum' := congrArg (fun k : ℝ => k*(2*t*spanHeight p q)) hab
  constructor
  · rw [hval]
    nlinarith only [mul_le_mul_of_nonneg_left hr'.1 ha,
      mul_le_mul_of_nonneg_left hs''.2 hb,hsum,hsum']
  · rw [hval]
    nlinarith only [mul_le_mul_of_nonneg_left hr'.2 ha,
      mul_le_mul_of_nonneg_left hs''.1 hb,hsum,hsum']

theorem support_pair_shared (C : Set P) (hv : Convex ℝ C) (p q : P)
    (hp : p∈C) (hq : q∈C) (hp' : 0<p.1) (hq' : 0<q.1)
    (hs : pairSupports C p q) :
    shared (liftedReflection C 0) 0 0 1 := by
  have hD : 0<spanHeight p q := add_pos hp' hq'
  obtain ⟨a,b,ha,hb,hab,hbal⟩ := balanced_weights p q hp'.le hq'.le hD
  let hi : P := (a*p.2-b*q.2,2*b)
  let lo : P := (b*q.2-a*p.2,2*a)
  have hhi : hi∈fiber (liftedReflection C 0) 0 := join_zero_member C p q hp hq a b ha hb hab hbal
  have hlo : lo∈fiber (liftedReflection C 0) 0 := join_zero_member C q p hq hp b a hb ha (by linarith) hbal.symm
  have hupper (t : ℝ) : spanHeight p q*longitudinal t hi=upperNumerator t p q :=
    balanced_numerator p q a b t hab hbal
  have hlower (t : ℝ) : spanHeight p q*longitudinal t lo=2*t*spanHeight p q-upperNumerator t p q := by
    have h := balanced_numerator q p b a t (by linarith) hbal.symm
    change spanHeight p q*longitudinal t (b*q.2-a*p.2,2*a)=_
    rw [show spanHeight p q=spanHeight q p by unfold spanHeight; ring,h]
    unfold spanHeight upperNumerator
    ring
  have hbnd (t : ℝ) (ht : t∈({0,1}:Set ℝ)) (z : P)
      (hz : z∈fiber (liftedReflection C 0) 0) :
      longitudinal t lo≤longitudinal t z ∧ longitudinal t z≤longitudinal t hi := by
    have h := support_bounds_fiber C hv p q t (hs t ht) z hz
    rw [← hlower t,← hupper t] at h
    exact ⟨le_of_mul_le_mul_left h.1 hD,le_of_mul_le_mul_left h.2 hD⟩
  intro _
  refine ⟨lo,hlo,hi,hhi,?_⟩
  intro z hz
  exact ⟨(hbnd 0 (by simp) z hz).1,(hbnd 0 (by simp) z hz).2,
    (hbnd 1 (by simp) z hz).1,(hbnd 1 (by simp) z hz).2⟩

theorem center_shared_iff_pair (C : Set P) (hv : Convex ℝ C)
    (hside : ∀ p∈C, 0≤p.1)
    (hzero : ∀ p∈C, p.1=0 → 0≤p.2 ∧ p.2≤1)
    (hA : (0,0)∈C) (hB : (0,1)∈C) :
    shared (liftedReflection C 0) 0 0 1 ↔
      ∃ p∈C, ∃ q∈C, 0<p.1 ∧ 0<q.1 ∧ pairSupports C p q := by
  exact ⟨shared_support_pair C hv hside hzero hA hB,
    fun ⟨p,hp,q,hq,hp',hq',hs⟩ => support_pair_shared C hv p q hp hq hp' hq' hs⟩

/-- The two retained support normals are independent: their slope
numerators differ by exactly two. A point attaining both is unique. -/
theorem two_supports_injective (p q z w : P) (hD : 0<spanHeight p q)
    (h₀ : supportRead 0 p q z=supportRead 0 p q w)
    (h₁ : supportRead 1 p q z=supportRead 1 p q w) : z=w := by
  have hd (x : P) : supportRead 1 p q x-supportRead 0 p q x=2*x.1 := by
    unfold supportRead slopeNumerator
    ring
  have hfirst : z.1=w.1 := by linarith [hd z,hd w]
  have hsecond : spanHeight p q*z.2=spanHeight p q*w.2 := by
    unfold supportRead at h₀
    rw [hfirst] at h₀
    linarith
  exact Prod.ext hfirst (mul_left_cancel₀ (ne_of_gt hD) hsecond)

def doubleRead (p q : P) : P →ₗ[ℝ] ℝ where
  toFun z := supportRead 0 p q z+supportRead 1 p q z
  map_add' z w := by simp [supportRead]; ring
  map_smul' a z := by simp [supportRead,smul_eq_mul]; ring

theorem pair_unique_max_min (C : Set P) (p q : P)
    (hD : 0<spanHeight p q) (hs : pairSupports C p q) :
    ∀ z∈C, (doubleRead p q z≤doubleRead p q p ∧
      (doubleRead p q z=doubleRead p q p → z=p)) ∧
      (doubleRead p q q≤doubleRead p q z ∧
      (doubleRead p q z=doubleRead p q q → z=q)) := by
  intro z hz
  have h₀ := hs 0 (by simp) z hz
  have h₁ := hs 1 (by simp) z hz
  have hv₀ := source_support_values p q 0
  have hv₁ := source_support_values p q 1
  change (supportRead 0 p q z+supportRead 1 p q z≤supportRead 0 p q p+supportRead 1 p q p ∧
    (supportRead 0 p q z+supportRead 1 p q z=supportRead 0 p q p+supportRead 1 p q p → z=p)) ∧
    (supportRead 0 p q q+supportRead 1 p q q≤supportRead 0 p q z+supportRead 1 p q z ∧
    (supportRead 0 p q z+supportRead 1 p q z=supportRead 0 p q q+supportRead 1 p q q → z=q))
  refine ⟨⟨by linarith [h₀.2,h₁.2,hv₀.1,hv₁.1],?_⟩,
    ⟨by linarith [h₀.1,h₁.1,hv₀.2,hv₁.2],?_⟩⟩
  · intro h
    exact two_supports_injective p q z p hD (by linarith [h₀.2,h₁.2,hv₀.1,hv₁.1])
      (by linarith [h₀.2,h₁.2,hv₀.1,hv₁.1])
  · intro h
    exact two_supports_injective p q z q hD (by linarith [h₀.1,h₁.1,hv₀.2,hv₁.2])
      (by linarith [h₀.1,h₁.1,hv₀.2,hv₁.2])

/-- Unique support points cannot be newly manufactured by convex closure. -/
theorem unique_max_in_generators (V : Set P) (f : P →ₗ[ℝ] ℝ) (p : P)
    (hp : p∈convexHull ℝ V)
    (h : ∀ z∈convexHull ℝ V, f z≤f p ∧ (f z=f p → z=p)) : p∈V := by
  by_contra hn
  have hv : V⊆{z | f z<f p} := by
    intro z hz
    have hz' := h z (subset_convexHull ℝ _ hz)
    exact lt_of_le_of_ne hz'.1 (fun he => hn (hz'.2 he ▸ hz))
  have hh := convexHull_min hv (convex_halfSpace_lt f.isLinear (f p)) hp
  exact (lt_irrefl (f p)) hh

theorem supporting_pair_in_generators (V : Set P) (p q : P)
    (hp : p∈convexHull ℝ V) (hq : q∈convexHull ℝ V)
    (hp' : 0<p.1) (hq' : 0<q.1)
    (hs : pairSupports (convexHull ℝ V) p q) :
    p∈V ∧ q∈V := by
  have h := pair_unique_max_min (convexHull ℝ V) p q (add_pos hp' hq') hs
  refine ⟨unique_max_in_generators V (doubleRead p q) p hp (fun z hz => (h z hz).1),?_⟩
  apply unique_max_in_generators V (-(doubleRead p q)) q hq
  intro z hz
  have h' := (h z hz).2
  exact ⟨by simpa using h'.1,fun he => h'.2 (by simpa using he)⟩

/-- Central slice equality reduces to a single actual ordered vertex
pair. The remaining full-area gate still quantifies all heights. -/
theorem polygon_center_pair_iff (V : Set P) (C : Set P) (hC : C=convexHull ℝ V)
    (hside : ∀ p∈C, 0≤p.1)
    (hzero : ∀ p∈C, p.1=0 → 0≤p.2 ∧ p.2≤1)
    (hA : (0,0)∈C) (hB : (0,1)∈C) :
    shared (liftedReflection C 0) 0 0 1 ↔
      ∃ p∈V, ∃ q∈V, 0<p.1 ∧ 0<q.1 ∧ pairSupports C p q := by
  have hv : Convex ℝ C := by rw [hC]; exact convex_convexHull _ _
  rw [center_shared_iff_pair C hv hside hzero hA hB]
  constructor
  · rintro ⟨p,hp,q,hq,hp',hq',hs⟩
    have h := supporting_pair_in_generators V p q (hC ▸ hp) (hC ▸ hq) hp' hq' (hC ▸ hs)
    exact ⟨p,h.1,q,h.2,hp',hq',hs⟩
  · rintro ⟨p,hp,q,hq,hp',hq',hs⟩
    refine ⟨p,?_,q,?_,hp',hq',hs⟩ <;> rw [hC]
    · exact subset_convexHull ℝ _ hp
    · exact subset_convexHull ℝ _ hq

def supportLinear (t : ℝ) (p q : P) : P →ₗ[ℝ] ℝ where
  toFun z := supportRead t p q z
  map_add' z w := by simp [supportRead]; ring
  map_smul' a z := by simp [supportRead,smul_eq_mul]; ring

/-- It is enough to check the recovered supporting inequalities on the
original generators. Convex closure makes no new violation. -/
theorem pair_supports_hull_iff (V : Set P) (p q : P) :
    pairSupports (convexHull ℝ V) p q ↔ pairSupports V p q := by
  constructor
  · intro h t ht z hz
    exact h t ht z (subset_convexHull ℝ _ hz)
  · intro h t ht z hz
    let f := supportLinear t p q
    let l := 2*t*spanHeight p q-upperNumerator t p q
    let u := upperNumerator t p q
    have hsub : V⊆{x | l≤f x} ∩ {x | f x≤u} := fun x hx => h t ht x hx
    have hcv : Convex ℝ ({x | l≤f x} ∩ {x | f x≤u}) :=
      (convex_halfSpace_ge f.isLinear l).inter (convex_halfSpace_le f.isLinear u)
    exact convexHull_min hsub hcv hz

theorem support_pair_distinct (C : Set P) (p q : P) (hp : 0<p.1)
    (hB : (0,1)∈C) (hs : pairSupports C p q) : p≠q := by
  rintro rfl
  have h := (hs 0 (by simp) (0,1) hB).2
  unfold supportRead spanHeight slopeNumerator upperNumerator at h
  norm_num at h
  nlinarith

theorem polygon_center_vertex_test (V : Set P) (C : Set P) (hC : C=convexHull ℝ V)
    (hside : ∀ p∈C, 0≤p.1)
    (hzero : ∀ p∈C, p.1=0 → 0≤p.2 ∧ p.2≤1)
    (hA : (0,0)∈C) (hB : (0,1)∈C) :
    shared (liftedReflection C 0) 0 0 1 ↔
      ∃ p∈V, ∃ q∈V, p≠q ∧ 0<p.1 ∧ 0<q.1 ∧ pairSupports V p q := by
  rw [polygon_center_pair_iff V C hC hside hzero hA hB]
  constructor
  · rintro ⟨p,hp,q,hq,hp',hq',hs⟩
    exact ⟨p,hp,q,hq,support_pair_distinct C p q hp' hB hs,hp',hq',
      (pair_supports_hull_iff V p q).mp (hC ▸ hs)⟩
  · rintro ⟨p,hp,q,hq,_,hp',hq',hs⟩
    exact ⟨p,hp,q,hq,hp',hq',hC.symm ▸ (pair_supports_hull_iff V p q).mpr hs⟩

/-- The original full midpoint equality necessarily passes the exact
vertex-pair test at height zero. This is not sufficient at other heights. -/
theorem polygon_area_requires_vertex_pair (V : Set P) (C : Set P) (hC : C=convexHull ℝ V)
    (hc : IsCompact C) (hint : (interior C).Nonempty)
    (hside : ∀ p∈C, 0≤p.1)
    (hzero : ∀ p∈C, p.1=0 → 0≤p.2 ∧ p.2≤1)
    (hA : (0,0)∈C) (hB : (0,1)∈C)
    (he : volume (reflectedHull C 0 (1/2)) =
      ENNReal.ofReal (1/2)*volume (reflectedHull C 0 0)+
      ENNReal.ofReal (1/2)*volume (reflectedHull C 0 1)) :
    ∃ p∈V, ∃ q∈V, p≠q ∧ 0<p.1 ∧ 0<q.1 ∧ pairSupports V p q := by
  have hv : Convex ℝ C := by rw [hC]; exact convex_convexHull _ _
  exact (polygon_center_vertex_test V C hC hside hzero hA hB).mp
    ((reflected_midpoint_iff_shared_all C 0 hc hv hint).mp he 0)

/-- The same original pair supports every direction in the whole
nonzero interval between the two endpoint normals. -/
theorem pair_supports_all_parameters (C : Set P) (p q : P) (hs : pairSupports C p q)
    (t : ℝ) (ht : 0≤t) (ht' : t≤1) (z : P) (hz : z∈C) :
    2*t*spanHeight p q-upperNumerator t p q≤supportRead t p q z ∧
      supportRead t p q z≤upperNumerator t p q := by
  have h₀ := hs 0 (by simp) z hz
  have h₁ := hs 1 (by simp) z hz
  have hread : supportRead t p q z=(1-t)*supportRead 0 p q z+t*supportRead 1 p q z := by
    unfold supportRead slopeNumerator; ring
  have hU : upperNumerator t p q=(1-t)*upperNumerator 0 p q+t*upperNumerator 1 p q := by
    unfold upperNumerator; ring
  have hL : 2*t*spanHeight p q-upperNumerator t p q =
      (1-t)*(2*0*spanHeight p q-upperNumerator 0 p q)+
      t*(2*1*spanHeight p q-upperNumerator 1 p q) := by
    unfold upperNumerator; ring
  have hnon : 0≤1-t := by linarith
  constructor
  · rw [hL,hread]
    exact add_le_add (mul_le_mul_of_nonneg_left h₀.1 hnon) (mul_le_mul_of_nonneg_left h₁.1 ht)
  · rw [hU,hread]
    exact add_le_add (mul_le_mul_of_nonneg_left h₀.2 hnon) (mul_le_mul_of_nonneg_left h₁.2 ht)

#print axioms join_zero_member
#print axioms balanced_numerator
#print axioms balanced_weights
#print axioms source_support_values
#print axioms upper_cross_identity
#print axioms lower_cross_identity
#print axioms maximal_pair_support
#print axioms common_max_pair
#print axioms shared_support_pair
#print axioms support_bounds_fiber
#print axioms support_pair_shared
#print axioms center_shared_iff_pair
#print axioms two_supports_injective
#print axioms pair_unique_max_min
#print axioms unique_max_in_generators
#print axioms supporting_pair_in_generators
#print axioms polygon_center_pair_iff
#print axioms pair_supports_hull_iff
#print axioms support_pair_distinct
#print axioms polygon_center_vertex_test
#print axioms polygon_area_requires_vertex_pair
#print axioms pair_supports_all_parameters
end SharedEdgeVertexPair
