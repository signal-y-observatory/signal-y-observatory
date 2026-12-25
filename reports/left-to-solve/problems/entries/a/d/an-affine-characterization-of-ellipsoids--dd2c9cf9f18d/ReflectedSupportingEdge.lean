import ReflectedAreaEquality

open Set MeasureTheory
open scoped ENNReal
namespace ReflectedSupportingEdge
open ReflectedAreaConvexity ReflectedAreaEquality

/-- Actual endpoints of the join, retained alongside their weights.
The anchor edge has been placed at height zero, with endpoints 0 and 1. -/
theorem join_coordinates (C : Set P) (hv : Convex ℝ C)
    (y : ℝ) (z : P) (hz : z ∈ fiber (liftedReflection C 0) y) :
    ∃ p∈C, ∃ q∈C, ∃ a b : ℝ, 0≤a ∧ 0≤b ∧ a+b=1 ∧
      y=a*p.1-b*q.1 ∧ z.1=a*p.2-b*q.2 ∧ z.2=2*b := by
  change (y,z) ∈ liftedReflection C 0 at hz
  unfold liftedReflection at hz
  have hn : C.Nonempty := by
    by_contra h
    have he := Set.not_nonempty_iff_eq_empty.mp h
    simp [he] at hz
  rw [(hv.linear_image fixedLift).convexHull_union (hv.affine_image (reflectedLift 0))
    (hn.image _) (hn.image _)] at hz
  obtain ⟨_,⟨p,hp,rfl⟩,_,⟨q,hq,rfl⟩,a,b,ha,hb,hab,he⟩ := mem_convexJoin.mp hz
  refine ⟨p,hp,q,hq,a,b,ha,hb,hab,?_,?_,?_⟩
  · have h := congrArg Prod.fst he
    change a*p.1+b*(2*(0:P).1-q.1)=y at h
    simp at h
    linarith
  · have h := congrArg (fun z : Lift => z.2.1) he
    change a*p.2+b*(2*(0:P).2-q.2)=z.1 at h
    simp at h
    linarith
  · have h := congrArg (fun z : Lift => z.2.2) he
    change a*0+b*2=z.2 at h
    linarith

theorem fixed_edge_member (C : Set P) {x : ℝ} (hx : (0,x) ∈ C) :
    (x,0) ∈ fiber (liftedReflection C 0) 0 := by
  change (0,(x,0)) ∈ convexHull ℝ (fixedLift '' C ∪ reflectedLift 0 '' C)
  apply subset_convexHull ℝ _
  exact Or.inl ⟨(0,x),hx,rfl⟩

theorem reflected_edge_member (C : Set P) {x : ℝ} (hx : (0,x) ∈ C) :
    (-x,2) ∈ fiber (liftedReflection C 0) 0 := by
  change (0,(-x,2)) ∈ convexHull ℝ (fixedLift '' C ∪ reflectedLift 0 '' C)
  apply subset_convexHull ℝ _
  exact Or.inr ⟨(0,x),hx,by change (2*0-0,2*0-x,2)=(0,-x,2); simp⟩

/-- At the highest original height there can be no reflected weight;
at the lowest reflected height there can be no original weight. -/
theorem top_face_exact (C : Set P) (hv : Convex ℝ C) (H : ℝ) (hH : 0<H)
    (hbound : ∀ p∈C, 0≤p.1 ∧ p.1≤H) (z : P) :
    z ∈ fiber (liftedReflection C 0) H ↔ (H,z.1)∈C ∧ z.2=0 := by
  constructor
  · intro hz
    obtain ⟨p,hp,q,hq,a,b,ha,hb,hab,hy,hu,hw⟩ := join_coordinates C hv H z hz
    have hap := mul_le_mul_of_nonneg_left (hbound p hp).2 ha
    have hbq := mul_nonneg hb (hbound q hq).1
    have hbH : b*H ≤ 0 := by nlinarith [congrArg (fun r : ℝ => r*H) hab]
    have hb0 : b=0 := by
      by_contra hn
      exact (not_lt_of_ge hbH) (mul_pos (lt_of_le_of_ne hb (Ne.symm hn)) hH)
    have ha1 : a=1 := by linarith
    rw [hb0,ha1] at hy hu
    rw [hb0] at hw
    simp at hy hu hw
    exact ⟨by rwa [hy,hu],hw⟩
  · rintro ⟨hp,hw⟩
    change (H,z)∈convexHull ℝ (fixedLift '' C ∪ reflectedLift 0 '' C)
    apply subset_convexHull ℝ _
    exact Or.inl ⟨(H,z.1),hp,by apply Prod.ext; rfl; exact Prod.ext rfl hw.symm⟩

theorem bottom_face_exact (C : Set P) (hv : Convex ℝ C) (H : ℝ) (hH : 0<H)
    (hbound : ∀ p∈C, 0≤p.1 ∧ p.1≤H) (z : P) :
    z ∈ fiber (liftedReflection C 0) (-H) ↔ (H,-z.1)∈C ∧ z.2=2 := by
  constructor
  · intro hz
    obtain ⟨p,hp,q,hq,a,b,ha,hb,hab,hy,hu,hw⟩ := join_coordinates C hv (-H) z hz
    have hap := mul_nonneg ha (hbound p hp).1
    have hbq := mul_le_mul_of_nonneg_left (hbound q hq).2 hb
    have haH : a*H ≤ 0 := by nlinarith [congrArg (fun r : ℝ => r*H) hab]
    have ha0 : a=0 := by
      by_contra hn
      exact (not_lt_of_ge haH) (mul_pos (lt_of_le_of_ne ha (Ne.symm hn)) hH)
    have hb1 : b=1 := by linarith
    rw [ha0,hb1] at hy hu
    rw [hb1] at hw
    simp at hy hu hw
    exact ⟨by simpa [hy,hu] using hq,hw⟩
  · rintro ⟨hp,hw⟩
    change (-H,z)∈convexHull ℝ (fixedLift '' C ∪ reflectedLift 0 '' C)
    apply subset_convexHull ℝ _
    exact Or.inr ⟨(H,-z.1),hp,by apply Prod.ext; simp [reflectedLift]; apply Prod.ext; simp [reflectedLift]; exact hw.symm⟩

/-- Shared extremality requires an actual mixed pair strictly above the
original edge, not merely two unrelated projected extrema. -/
theorem shared_edge_pair (C : Set P) (hv : Convex ℝ C)
    (hside : ∀ p∈C, 0≤p.1)
    (hzero : ∀ p∈C, p.1=0 → 0≤p.2 ∧ p.2≤1)
    (hA : (0,0)∈C) (hB : (0,1)∈C)
    (hs : shared (liftedReflection C 0) 0 0 1) :
    ∃ p∈C, ∃ q∈C, ∃ a b : ℝ, 0<a ∧ 0<b ∧ a+b=1 ∧
      0<p.1 ∧ 0<q.1 ∧ a*p.1=b*q.1 ∧
      1≤a*p.2-b*q.2 ∧ 2≤a*p.2-b*q.2+2*b := by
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
  exact ⟨p,hp,q,hq,a,b,ha',hb',hab,hp',hq',by linarith,hu1,hu2⟩

/-- An affine strip of width one with the edge endpoints on its two sides
rules out shared extrema, regardless of the rest of the body. -/
theorem strip_obstructs_shared (C : Set P) (hv : Convex ℝ C) (k : ℝ)
    (hside : ∀ p∈C, 0≤p.1)
    (hstrip : ∀ p∈C, 0≤p.2-k*p.1 ∧ p.2-k*p.1≤1)
    (hA : (0,0)∈C) (hB : (0,1)∈C) :
    ¬ shared (liftedReflection C 0) 0 0 1 := by
  intro hs
  have hzero : ∀ p∈C, p.1=0 → 0≤p.2 ∧ p.2≤1 := by
    intro p hp h
    simpa [h] using hstrip p hp
  obtain ⟨p,hp,q,hq,a,b,ha,hb,hab,_,_,hy,hu,_⟩ :=
    shared_edge_pair C hv hside hzero hA hB hs
  have hp' := mul_le_mul_of_nonneg_left (hstrip p hp).2 ha.le
  have hq' := mul_nonneg hb.le (hstrip q hq).1
  have hk := congrArg (fun r : ℝ => k*r) hy
  nlinarith only [hp',hq',hk,hu,hab,hb]

/-- Consequently actual area cannot be constant on an original edge
which is the full width of such a strip. -/
theorem strip_obstructs_midpoint_equality (C : Set P) (hc : IsCompact C)
    (hv : Convex ℝ C) (hint : (interior C).Nonempty) (k : ℝ)
    (hside : ∀ p∈C, 0≤p.1)
    (hstrip : ∀ p∈C, 0≤p.2-k*p.1 ∧ p.2-k*p.1≤1)
    (hA : (0,0)∈C) (hB : (0,1)∈C) :
    volume (reflectedHull C 0 (1/2)) ≠
      ENNReal.ofReal (1/2)*volume (reflectedHull C 0 0)+
      ENNReal.ofReal (1/2)*volume (reflectedHull C 0 1) := by
  intro he
  exact strip_obstructs_shared C hv k hside hstrip hA hB
    ((reflected_midpoint_iff_shared_all C 0 hc hv hint).mp he 0)

/-- The obstruction is a strict drop at the midpoint, not simply
a failure of some proposed witness. -/
theorem strip_strict_drop (C : Set P) (hc : IsCompact C) (hv : Convex ℝ C)
    (hint : (interior C).Nonempty) (k : ℝ)
    (hside : ∀ p∈C, 0≤p.1)
    (hstrip : ∀ p∈C, 0≤p.2-k*p.1 ∧ p.2-k*p.1≤1)
    (hA : (0,0)∈C) (hB : (0,1)∈C) :
    volume (reflectedHull C 0 (1/2)) <
      ENNReal.ofReal (1/2)*volume (reflectedHull C 0 0)+
      ENNReal.ofReal (1/2)*volume (reflectedHull C 0 1) := by
  apply lt_of_le_of_ne _ (strip_obstructs_midpoint_equality C hc hv hint k hside hstrip hA hB)
  have h := shadow_volume_convex (liftedReflection C 0)
    (liftedReflection_compact C 0 hc hv (hint.mono interior_subset))
    (liftedReflection_convex C 0) 0 1 (1/2) (1/2) (by norm_num) (by norm_num) (by norm_num)
  simpa [exact_reflected_shadow] using h

/-- A constant edge reading requires the original body to escape every
width-one shear strip based on that edge. -/
theorem constant_edge_escapes_every_strip (C : Set P) (hc : IsCompact C)
    (hv : Convex ℝ C) (hint : (interior C).Nonempty)
    (hside : ∀ p∈C, 0≤p.1) (hA : (0,0)∈C) (hB : (0,1)∈C)
    (he : volume (reflectedHull C 0 (1/2)) =
      ENNReal.ofReal (1/2)*volume (reflectedHull C 0 0)+
      ENNReal.ofReal (1/2)*volume (reflectedHull C 0 1)) :
    ∀ k : ℝ, ∃ p∈C, p.2-k*p.1<0 ∨ 1<p.2-k*p.1 := by
  intro k
  by_contra h
  push Not at h
  exact strip_obstructs_midpoint_equality C hc hv hint k hside
    (fun p hp => ⟨(h p hp).1,(h p hp).2⟩) hA hB he

/-- The longer of two parallel faces of this trapezoidal hull is an
obstructing edge. The opposite face may degenerate to a single point. -/
theorem parallel_face_strip (H u v : ℝ) (hH : 0<H) (huv : u≤v) (hw : v-u≤1) :
    ∀ p∈convexHull ℝ ({(0,0),(0,1),(H,u),(H,v)} : Set P),
      0≤p.1 ∧ 0≤p.2-(u/H)*p.1 ∧ p.2-(u/H)*p.1≤1 := by
  let T : Set P := {p | 0≤p.1 ∧ 0≤p.2-(u/H)*p.1 ∧ p.2-(u/H)*p.1≤1}
  have hT : Convex ℝ T := by
    intro x hx y hy a b ha hb hab
    change 0≤x.1 ∧ 0≤x.2-(u/H)*x.1 ∧ x.2-(u/H)*x.1≤1 at hx
    change 0≤y.1 ∧ 0≤y.2-(u/H)*y.1 ∧ y.2-(u/H)*y.1≤1 at hy
    change 0≤a*x.1+b*y.1 ∧ 0≤a*x.2+b*y.2-(u/H)*(a*x.1+b*y.1) ∧
      a*x.2+b*y.2-(u/H)*(a*x.1+b*y.1)≤1
    refine ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1), ?_, ?_⟩
    · nlinarith only [mul_nonneg ha hx.2.1,mul_nonneg hb hy.2.1]
    · nlinarith only [mul_le_mul_of_nonneg_left hx.2.2 ha,
          mul_le_mul_of_nonneg_left hy.2.2 hb,hab]
  have hverts : ({(0,0),(0,1),(H,u),(H,v)} : Set P) ⊆ T := by
    intro p hp
    simp only [mem_insert_iff,mem_singleton_iff] at hp
    have hcancel : u/H*H=u := div_mul_cancel₀ u (ne_of_gt hH)
    rcases hp with rfl|rfl|rfl|rfl
    · simp [T]
    · norm_num [T]
    · change 0≤H ∧ 0≤u-u/H*H ∧ u-u/H*H≤1
      rw [hcancel]; simp [hH.le]
    · change 0≤H ∧ 0≤v-u/H*H ∧ v-u/H*H≤1
      rw [hcancel]; exact ⟨hH.le,sub_nonneg.mpr huv,hw⟩
  exact fun p hp => convexHull_min hverts hT hp

theorem trapezoid_strict_drop (H u v : ℝ) (hH : 0<H) (huv : u≤v) (hw : v-u≤1)
    (C : Set P) (he : C=convexHull ℝ ({(0,0),(0,1),(H,u),(H,v)} : Set P))
    (hc : IsCompact C) (hint : (interior C).Nonempty) :
    volume (reflectedHull C 0 (1/2)) <
      ENNReal.ofReal (1/2)*volume (reflectedHull C 0 0)+
      ENNReal.ofReal (1/2)*volume (reflectedHull C 0 1) := by
  have hg : ∀ p∈C, 0≤p.1 ∧ 0≤p.2-(u/H)*p.1 ∧ p.2-(u/H)*p.1≤1 := by
    rw [he]
    exact parallel_face_strip H u v hH huv hw
  have hv : Convex ℝ C := by rw [he]; exact convex_convexHull _ _
  apply strip_strict_drop C hc hv hint (u/H) (fun p hp => (hg p hp).1) (fun p hp => (hg p hp).2)
  · rw [he]; exact subset_convexHull ℝ _ (by simp)
  · rw [he]; exact subset_convexHull ℝ _ (by simp)

#print axioms join_coordinates
#print axioms fixed_edge_member
#print axioms reflected_edge_member
#print axioms top_face_exact
#print axioms bottom_face_exact
#print axioms shared_edge_pair
#print axioms strip_obstructs_shared
#print axioms strip_obstructs_midpoint_equality
#print axioms strip_strict_drop
#print axioms constant_edge_escapes_every_strip
#print axioms parallel_face_strip
#print axioms trapezoid_strict_drop
end ReflectedSupportingEdge
