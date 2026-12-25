import PolygonHullRecovery

open Set MeasureTheory
open scoped BigOperators ENNReal Pointwise
namespace PolygonEventArea
open PolygonReflectedEvents
open PolygonBoundaryRecovery (edge edge_invariant between_segment segment_between)
abbrev V := Fin 2 → ℝ

def vec (p : P) : V := ![p.1,p.2]

theorem vec_injective : Function.Injective vec := by
  intro x y h
  exact Prod.ext (congrFun h 0) (congrFun h 1)

theorem vec_segment (A B z : P) :
    vec z ∈ segment ℝ (vec A) (vec B) ↔ z ∈ segment ℝ A B := by
  constructor
  · rintro ⟨u,v,hu,hv,huv,h⟩
    exact ⟨u,v,hu,hv,huv,Prod.ext (congrFun h 0) (congrFun h 1)⟩
  · rintro ⟨u,v,hu,hv,huv,h⟩
    refine ⟨u,v,hu,hv,huv,?_⟩
    funext i; fin_cases i
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h

theorem side_vec (A B z : P) :
    PolygonFrontierCertificate.side (vec A) (vec B) (vec z) = orient A B z := rfl

theorem det_vec (A B : P) : PolygonFanArea.det (vec A) (vec B)=det A B := rfl

section Family
variable {ι : Type*} [Fintype ι]
variable (a : ι → P) (d : P) (w : ι → ℝ)
def vertices (t : ℝ) (i : ι) : V := vec (point a d w i t)
def K (t : ℝ) : Set V := convexHull ℝ (range (vertices a d w t))
noncomputable def area (t : ℝ) : ℝ := (volume (K a d w t)).toReal

omit [Fintype ι] in
theorem edge_to_maximal (i j : ι) (t : ℝ) :
    edge a d w i j t ↔
      vertices a d w t i ≠ vertices a d w t j ∧
      (∀ k, 0 ≤ PolygonFrontierCertificate.side (vertices a d w t i)
        (vertices a d w t j) (vertices a d w t k)) ∧
      (∀ k, PolygonFrontierCertificate.side (vertices a d w t i)
        (vertices a d w t j) (vertices a d w t k)=0 →
        vertices a d w t k ∈ segment ℝ (vertices a d w t i) (vertices a d w t j)) := by
  constructor
  · rintro ⟨hn,hs,hm⟩
    refine ⟨fun he => hn (vec_injective he),hs,?_⟩
    intro k hk
    obtain ⟨hx,hy⟩ := hm k hk
    apply (vec_segment _ _ _).mpr
    exact between_segment _ _ _ hn hk hx hy
  · rintro ⟨hn,hs,hm⟩
    refine ⟨fun he => hn (congrArg vec he),hs,?_⟩
    intro k hk
    exact segment_between _ _ _ ((vec_segment _ _ _).mp (hm k hk))

variable {κ : Type*} [Fintype κ]
/-- Complete maximal faces with deliberately separate duplicate and
coverage conditions. A cross-side witness distinguishes any two faces. -/
def cert (L R : κ → ι) (t : ℝ) : Prop :=
  (∀ e, edge a d w (L e) (R e) t) ∧
  (∀ i j, edge a d w i j t → ∃ e,
    point a d w (L e) t=point a d w i t ∧ point a d w (R e) t=point a d w j t) ∧
  (∀ e f, e≠f →
    orient (point a d w (L e) t) (point a d w (R e) t) (point a d w (L f) t) ≠0 ∨
    orient (point a d w (L e) t) (point a d w (R e) t) (point a d w (R f) t) ≠0 ∨
    orient (point a d w (L f) t) (point a d w (R f) t) (point a d w (L e) t) ≠0 ∨
    orient (point a d w (L f) t) (point a d w (R f) t) (point a d w (R e) t) ≠0)

omit [Fintype κ] in
theorem cert_transport (L R : κ → ι) (s t l r : ℝ)
    (hs : l<s ∧ s<r) (ht : l<t ∧ t<r) (h : noEvent a d w l r)
    (hc : cert a d w L R s) : cert a d w L R t := by
  refine ⟨?_,?_,?_⟩
  · intro e
    exact (edge_invariant a d w (L e) (R e) s t l r hs ht h).mp (hc.1 e)
  · intro i j he
    obtain ⟨e,hL,hR⟩ := hc.2.1 i j ((edge_invariant a d w i j s t l r hs ht h).mpr he)
    exact ⟨e,(collision_invariant a d w (L e) i s t l r hs ht h).mp hL,
      (collision_invariant a d w (R e) j s t l r hs ht h).mp hR⟩
  · intro e f hne
    have nonzero (i j k : ι) :
        orient (point a d w i s) (point a d w j s) (point a d w k s) ≠ 0 →
        orient (point a d w i t) (point a d w j t) (point a d w k t) ≠ 0 := by
      intro h1 h2
      exact h1 ((orientation_signs a d w i j k s t l r hs ht h).2.1.mpr h2)
    rcases hc.2.2 e f hne with h1|h2|h3|h4
    · exact Or.inl (nonzero _ _ _ h1)
    · exact Or.inr (Or.inl (nonzero _ _ _ h2))
    · exact Or.inr (Or.inr (Or.inl (nonzero _ _ _ h3)))
    · exact Or.inr (Or.inr (Or.inr (nonzero _ _ _ h4)))

omit [Fintype ι] [Fintype κ] in
theorem cert_distinct (L R : κ → ι) (t : ℝ) (hc : cert a d w L R t)
    (e f : κ) (hne : e≠f) :
    segment ℝ (vertices a d w t (L e)) (vertices a d w t (R e)) ≠
    segment ℝ (vertices a d w t (L f)) (vertices a d w t (R f)) := by
  intro he
  have h1 := PolygonHullRecovery.segment_side_zero _ _ _ (show vertices a d w t (L f) ∈
      segment ℝ (vertices a d w t (L e)) (vertices a d w t (R e)) by
      rw [he]; exact left_mem_segment ℝ _ _)
  have h2 := PolygonHullRecovery.segment_side_zero _ _ _ (show vertices a d w t (R f) ∈
      segment ℝ (vertices a d w t (L e)) (vertices a d w t (R e)) by
      rw [he]; exact right_mem_segment ℝ _ _)
  have h3 := PolygonHullRecovery.segment_side_zero _ _ _ (show vertices a d w t (L e) ∈
      segment ℝ (vertices a d w t (L f)) (vertices a d w t (R f)) by
      rw [← he]; exact left_mem_segment ℝ _ _)
  have h4 := PolygonHullRecovery.segment_side_zero _ _ _ (show vertices a d w t (R e) ∈
      segment ℝ (vertices a d w t (L f)) (vertices a d w t (R f)) by
      rw [← he]; exact right_mem_segment ℝ _ _)
  rcases hc.2.2 e f hne with h|h|h|h <;> exact h (by assumption)

theorem cert_area [Nonempty ι] [Nonempty κ] (L R : κ → ι) (t : ℝ)
    (h0 : 0 ∈ interior (K a d w t)) (hc : cert a d w L R t) :
    area a d w t = (∑ e, det (point a d w (L e) t) (point a d w (R e) t))/2 := by
  have H (e : κ) := (edge_to_maximal a d w (L e) (R e) t).mp (hc.1 e)
  have hv := PolygonHullRecovery.complete_faces_area (vertices a d w t) L R h0
    (fun e => (H e).1) (fun e => (H e).2.1) (fun e => (H e).2.2)
    (fun i j hn hs hm => by
      obtain ⟨e,he1,he2⟩ := hc.2.1 i j ((edge_to_maximal a d w i j t).mpr ⟨hn,hs,hm⟩)
      exact ⟨e,congrArg vec he1,congrArg vec he2⟩)
    (cert_distinct a d w L R t hc)
  have hpos (e : κ) : 0 ≤ det (point a d w (L e) t) (point a d w (R e) t) := by
    have he := PolygonHullRecovery.side_hull_nonneg (vertices a d w t) _ _ (H e).2.1
      (interior_subset h0)
    change 0 ≤ PolygonFrontierCertificate.side (vertices a d w t (L e)) (vertices a d w t (R e)) 0 at he
    rw [PolygonFrontierCertificate.side_center,vertices,vertices,det_vec] at he
    exact he
  have hsum : 0 ≤ (∑ e, det (point a d w (L e) t) (point a d w (R e) t))/2 :=
    div_nonneg (Finset.sum_nonneg fun e _ => hpos e) (by norm_num)
  unfold area K
  rw [hv,ENNReal.toReal_ofReal]
  · simp only [vertices,det_vec]
  · simpa only [vertices,det_vec] using hsum

def baseSum (L R : κ → ι) : ℝ := ∑ e, det (a (L e)) (a (R e))
def slopeSum (L R : κ → ι) : ℝ :=
  ∑ e, (w (R e)*det (a (L e)) d+w (L e)*det d (a (R e)))

omit [Fintype ι] in
theorem sum_affine (L R : κ → ι) (t : ℝ) :
    (∑ e, det (point a d w (L e) t) (point a d w (R e) t)) =
      baseSum a L R+t*slopeSum a d w L R := by
  simp only [point,determinant_affine,baseSum,slopeSum]
  rw [Finset.sum_add_distrib,Finset.mul_sum]

theorem interval_area [Nonempty ι] [Nonempty κ] (L R : κ → ι) (s l r : ℝ)
    (hs : l<s ∧ s<r) (h : noEvent a d w l r)
    (hc : cert a d w L R s)
    (h0 : ∀ t, l<t → t<r → 0∈interior (K a d w t)) :
    ∀ t, l<t → t<r →
    area a d w t = (baseSum a L R+t*slopeSum a d w L R)/2 := by
  intro t hl hr
  rw [cert_area a d w L R t (h0 t hl hr) (cert_transport a d w L R s t l r hs ⟨hl,hr⟩ h hc),
    sum_affine]
end Family

/-- Sample all events and two interior trisection points of each pair.
Only consecutive pairs are necessary, but the larger finite set avoids
a separate sorted-index convention. -/
noncomputable def samples (E : Finset ℝ) : Finset ℝ := by
  classical
  exact E ∪ (E ×ˢ E).image (fun (a,b) => (2*a+b)/3) ∪
    (E ×ˢ E).image (fun (a,b) => (a+2*b)/3)

theorem sample_bound (E : Finset ℝ) :
    (samples E).card ≤ E.card + 2*E.card^2 := by
  classical
  unfold samples
  let L := (E ×ˢ E).image (fun (a,b) => (2*a+b)/3)
  let R := (E ×ˢ E).image (fun (a,b) => (a+2*b)/3)
  change (E ∪ L ∪ R).card ≤ _
  have hL : L.card ≤ E.card^2 := by
    calc
      L.card ≤ (E ×ˢ E).card := Finset.card_image_le
      _ = _ := by simp [Finset.card_product,pow_two]
  have hR : R.card ≤ E.card^2 := by
    calc
      R.card ≤ (E ×ˢ E).card := Finset.card_image_le
      _ = _ := by simp [Finset.card_product,pow_two]
  have h1 := Finset.card_union_le E L
  have h2 := Finset.card_union_le (E ∪ L) R
  omega

theorem sample_event (E : Finset ℝ) (x : ℝ) (hx : x∈E) : x∈samples E := by
  classical
  exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)

theorem sample_left (E : Finset ℝ) (a b : ℝ) (ha : a∈E) (hb : b∈E) :
    (2*a+b)/3 ∈ samples E := by
  classical
  exact Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,rfl⟩))

theorem sample_right (E : Finset ℝ) (a b : ℝ) (ha : a∈E) (hb : b∈E) :
    (a+2*b)/3 ∈ samples E := by
  classical
  exact Finset.mem_union_right _ (Finset.mem_image.mpr
    ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,rfl⟩)

theorem adjacent_events (E : Finset ℝ) (h0 : 0∈E) (h1 : 1∈E) (x : ℝ)
    (hx0 : 0≤x) (hx1 : x≤1) (hx : x∉E) :
    ∃ a∈E, ∃ b∈E, 0≤a ∧ a<x ∧ x<b ∧ b≤1 ∧
      ∀ z∈E, ¬ (a<z ∧ z<b) := by
  classical
  let L := E.filter (fun z => 0≤z ∧ z<x)
  let R := E.filter (fun z => x<z ∧ z≤1)
  have ha : 0<x := lt_of_le_of_ne hx0 (fun h => hx (h ▸ h0))
  have hb : x<1 := lt_of_le_of_ne hx1 (fun h => hx (h ▸ h1))
  have hL : L.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨h0,le_rfl,ha⟩⟩
  have hR : R.Nonempty := ⟨1,Finset.mem_filter.mpr ⟨h1,hb,le_rfl⟩⟩
  obtain ⟨a,ham,haMax⟩ := L.exists_max_image id hL
  obtain ⟨b,hbm,hbMin⟩ := R.exists_min_image id hR
  obtain ⟨haE,ha0,hax⟩ := Finset.mem_filter.mp ham
  obtain ⟨hbE,hxb,hb1⟩ := Finset.mem_filter.mp hbm
  refine ⟨a,haE,b,hbE,ha0,hax,hxb,hb1,?_⟩
  intro z hz h
  rcases lt_trichotomy z x with hzx|he|hxz
  · have hzm : z∈L := Finset.mem_filter.mpr ⟨hz,by linarith [h.1],hzx⟩
    exact (not_lt_of_ge (haMax z hzm)) h.1
  · exact hx (he ▸ hz)
  · have hzm : z∈R := Finset.mem_filter.mpr ⟨hz,hxz,by linarith [h.2]⟩
    exact (not_lt_of_ge (hbMin z hzm)) h.2

theorem finite_constancy (E : Finset ℝ) (h0 : 0∈E) (h1 : 1∈E) (f : ℝ → ℝ)
    (hlocal : ∀ a b, 0≤a → a<b → b≤1 → (∀ z∈E, ¬(a<z ∧ z<b)) →
      ∃ A B : ℝ, ∀ t, a<t → t<b → f t=A+B*t) (C : ℝ) :
    (∀ t∈samples E, 0≤t → t≤1 → f t=C) ↔
      (∀ t, 0≤t → t≤1 → f t=C) := by
  constructor
  · intro h t ht0 ht1
    by_cases he : t∈E
    · exact h t (sample_event E t he) ht0 ht1
    obtain ⟨a,ha,b,hb,ha0,hat,htb,hb1,hno⟩ := adjacent_events E h0 h1 t ht0 ht1 he
    obtain ⟨A,B,hAB⟩ := hlocal a b ha0 (hat.trans htb) hb1 hno
    have hL := h ((2*a+b)/3) (sample_left E a b ha hb) (by linarith) (by linarith)
    have hR := h ((a+2*b)/3) (sample_right E a b ha hb) (by linarith) (by linarith)
    rw [hAB _ (by linarith) (by linarith)] at hL hR
    have hB : B=0 := by
      have hprod : B*((b-a)/3)=0 := by linear_combination hR-hL
      exact (mul_eq_zero.mp hprod).resolve_right (by linarith)
    rw [hB] at hL
    rw [hAB t hat htb,hB]
    simpa using hL
  · intro h t _ ht0 ht1
    exact h t ht0 ht1

/-- The complete face certificate is needed only once in each open
event interval. All other area readings reduce to one affine function.
Events themselves are sampled directly, so no continuity theorem is
needed to handle collisions at the endpoints. -/
theorem event_constancy {ι : Type*} [Fintype ι] [Nonempty ι]
    (a : ι → P) (d : P) (w : ι → ℝ)
    (h0 : ∀ t, 0≤t → t≤1 → 0∈interior (K a d w t))
    (hcert : ∀ l r, 0≤l → l<r → r≤1 → noEvent a d w l r →
      ∃ n : ℕ, 0<n ∧ ∃ L R : Fin n → ι, cert a d w L R ((l+r)/2))
    (C : ℝ) :
    (∀ t∈samples (events a d w), 0≤t → t≤1 → area a d w t=C) ↔
      (∀ t, 0≤t → t≤1 → area a d w t=C) := by
  classical
  have hz : (0:ℝ)∈events a d w := by simp [events]
  have ho : (1:ℝ)∈events a d w := by simp [events]
  apply finite_constancy (events a d w) hz ho (area a d w) ?_ C
  intro l r hl hlr hr hno
  obtain ⟨n,hn,L,R,hc⟩ := hcert l r hl hlr hr hno
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have hs : l<(l+r)/2 ∧ (l+r)/2<r := by constructor <;> linarith
  refine ⟨baseSum a L R/2,slopeSum a d w L R/2,?_⟩
  intro t hlt htr
  rw [interval_area a d w L R ((l+r)/2) l r hs hno hc
    (fun t hlt htr => h0 t (by linarith) (by linarith)) t hlt htr]
  ring

#print axioms event_constancy
#print axioms vec_injective
#print axioms vec_segment
#print axioms side_vec
#print axioms det_vec
#print axioms edge_to_maximal
#print axioms cert_transport
#print axioms cert_distinct
#print axioms cert_area
#print axioms sum_affine
#print axioms interval_area
#print axioms sample_bound
#print axioms sample_event
#print axioms sample_left
#print axioms sample_right
#print axioms adjacent_events
#print axioms finite_constancy
end PolygonEventArea
