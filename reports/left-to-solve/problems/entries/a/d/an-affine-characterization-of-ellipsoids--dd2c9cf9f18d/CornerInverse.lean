import PolygonEqualSupportHeight
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace CornerInverse
open ReflectedAreaConvexity SharedEdgeVertexPair PolygonEqualSupportHeight

/-- The midpoint reading of the retained original pair in slope k.
Its intersection with the original support line is (0, anchor). -/
noncomputable def inverseAnchor (p q : P) (k : ℝ) : ℝ :=
  (p.2+q.2-k*spanHeight p q)/2

def midlinePoint (t k x : ℝ) : P := (x,t+k*x)

theorem inverse_anchor_equiv (p q : P) (hD : 0<spanHeight p q) (k t : ℝ) :
    inverseAnchor p q k=t ↔ k=slopeNumerator t p q/spanHeight p q := by
  unfold inverseAnchor slopeNumerator
  constructor
  · intro h
    apply (eq_div_iff (ne_of_gt hD)).mpr
    linarith
  · intro h
    have he := (eq_div_iff (ne_of_gt hD)).mp h
    linarith

/-- Exactly the slope interval whose balanced line recovers a
member of the original actual maximal face. The full common
normal cone may contain additional slopes and is not identified
with this interval. -/
theorem inverse_segment_membership (C : Set P) (hv : Convex ℝ C)
    (hzero : ∀ z∈C,z.1=0→0≤z.2 ∧ z.2≤1)
    (hA : (0,0)∈C) (hB : (0,1)∈C)
    (p q : P) (hD : 0<spanHeight p q) (k : ℝ) :
    (0,inverseAnchor p q k)∈C ↔
      slopeNumerator 1 p q/spanHeight p q≤k ∧ k≤slopeNumerator 0 p q/spanHeight p q := by
  have hmem (t : ℝ) : (0,t)∈C ↔ 0≤t ∧ t≤1 := by
    constructor
    · exact fun h=>hzero _ h rfl
    · rintro ⟨ht,ht'⟩
      have h := hv hA hB (sub_nonneg.mpr ht') ht (show (1-t)+t=1 by ring)
      simpa using h
  rw [hmem,div_le_iff₀ hD,le_div_iff₀ hD]
  unfold inverseAnchor slopeNumerator
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

/-- Same midpoint line through the actual pair, with equal heights
giving the midpoint at transverse coordinate p.1. -/
theorem midline_contains_pair_midpoint (p q : P) (he : p.1=q.1) (k : ℝ) :
    midlinePoint (inverseAnchor p q k) k p.1=(1/2:ℝ) • p+(1/2:ℝ) • q := by
  apply Prod.ext
  · change p.1=1/2*p.1+1/2*q.1; rw [← he]; ring
  · change inverseAnchor p q k+k*p.1=1/2*p.2+1/2*q.2
    unfold inverseAnchor spanHeight; rw [← he]; ring

/-- Recover the other original boundary contact of the balanced line.
The complete feasible parameter interval is retained. No sample
or assumption of strict convexity is involved. -/
theorem midline_section_exact (C : Set P) (hc : IsCompact C) (hv : Convex ℝ C)
    (hside : ∀ z∈C,0≤z.1) (t k : ℝ)
    (hA : (0,t)∈C) (h : ℝ) (hh : 0<h) (hm : midlinePoint t k h∈C) :
    ∃ R : ℝ, h≤R ∧
      (∀ x : ℝ, midlinePoint t k x∈C ↔ 0≤x ∧ x≤R) ∧
      midlinePoint t k R∈frontier C := by
  let S := C ∩ {z : P | z.2=t+k*z.1}
  have hclosed : IsClosed {z : P | z.2=t+k*z.1} :=
    isClosed_eq continuous_snd (by fun_prop)
  have hS : IsCompact S := hc.inter_right hclosed
  have hS0 : (0,t)∈S := ⟨hA,by change t=t+k*0; ring⟩
  have hn : S.Nonempty := ⟨(0,t),hS0⟩
  obtain ⟨R,hR⟩ := (hS.image continuous_fst).exists_isGreatest (hn.image Prod.fst)
  obtain ⟨r,hr,hrR⟩ := hR.1
  have hrform : r=midlinePoint t k R := by
    apply Prod.ext hrR
    change r.2=t+k*R
    have he := hr.2
    change r.2=t+k*r.1 at he
    rwa [hrR] at he
  have hRmem : midlinePoint t k R∈C := hrform ▸ hr.1
  have hmh : midlinePoint t k h∈S := ⟨hm,rfl⟩
  have hle : h≤R := hR.2 ⟨_,hmh,rfl⟩
  have hRpos : 0<R := hh.trans_le hle
  have hbound (x : ℝ) : midlinePoint t k x∈C ↔ 0≤x ∧ x≤R := by
    constructor
    · intro hx
      exact ⟨hside _ hx,hR.2 ⟨_,⟨hx,rfl⟩,rfl⟩⟩
    · rintro ⟨hx,hxR⟩
      let a := x/R
      have ha : 0≤a := div_nonneg hx hRpos.le
      have ha₁ : a≤1 := (div_le_one hRpos).mpr hxR
      have haR : a*R=x := by unfold a; field_simp
      have hmix := hv hA hRmem (sub_nonneg.mpr ha₁) ha (show (1-a)+a=1 by ring)
      have e : (1-a) • ((0,t):P)+a • midlinePoint t k R=midlinePoint t k x := by
        apply Prod.ext
        · change (1-a)*0+a*R=x; simpa using haR
        · change (1-a)*t+a*(t+k*R)=t+k*x
          calc
            _ = t+k*(a*R) := by ring
            _ = _ := by rw [haR]
      rwa [e] at hmix
  refine ⟨R,hle,hbound,?_⟩
  rw [frontier, hc.isClosed.closure_eq]
  refine ⟨hRmem,?_⟩
  intro hin
  have hcon : Continuous (fun s : ℝ=>midlinePoint t k s) := by unfold midlinePoint; fun_prop
  have hn : {s : ℝ | midlinePoint t k s∈interior C}∈𝓝 R :=
    (isOpen_interior.preimage hcon).mem_nhds hin
  obtain ⟨ε,hε,hball⟩ := Metric.eventually_nhds_iff.mp hn
  have hb : dist (R+ε/2) R<ε := by rw [Real.dist_eq]; rw [show R+ε/2-R=ε/2 by ring,abs_of_pos (by linarith)]; linarith
  have hbad := (hbound _).mp (interior_subset (hball hb))
  linarith [hbad.2]

/-- All actual one-sided movements from either recovered corner
obey the two original support-normal inequalities. -/
theorem one_sided_support_sign (C : Set P) (L : P →ₗ[ℝ] ℝ)
    (p : P) (hmax : ∀ z∈C,L z≤L p)
    (γ : ℝ→P) (v : P) (hγ : HasDerivWithinAt γ v (Ici 0) 0)
    (ha : γ 0=p) (hmem : ∀ t≥0,γ t∈C) : L v≤0 := by
  let F := L.toContinuousLinearMap
  have hF (z : P) : F z=L z := rfl
  have hd : HasDerivWithinAt (fun t=>L (γ t)) (L v) (Ici 0) 0 := by
    have h := F.hasFDerivAt.comp_hasDerivWithinAt 0 hγ
    simpa only [Function.comp_def,hF] using h
  have hm : IsLocalMaxOn (fun t=>L (γ t)) (Ici 0) 0 := by
    apply eventually_nhdsWithin_iff.mpr
    apply Eventually.of_forall
    intro t ht
    change L (γ t)≤L (γ 0)
    rw [ha]; exact hmax _ (hmem t ht)
  have ht : (1:ℝ)∈posTangentConeAt (Ici (0:ℝ)) 0 := by
    apply mem_posTangentConeAt_of_segment_subset
    rw [zero_add,segment_eq_Icc (by norm_num : (0:ℝ)≤1)]
    exact Icc_subset_Ici_self
  have e := hm.hasFDerivWithinAt_nonpos hd.hasFDerivWithinAt ht
  simpa using e

theorem corner_tangent_constraints (C : Set P) (p q : P)
    (hs : pairSupports C p q)
    (γ δ : ℝ→P) (v w : P)
    (hg : γ 0=p) (hd : δ 0=q)
    (hγ : HasDerivWithinAt γ v (Ici 0) 0)
    (hδ : HasDerivWithinAt δ w (Ici 0) 0)
    (hmem : ∀ t≥0,γ t∈C) (hmem' : ∀ t≥0,δ t∈C) :
    (∀ t∈Icc (0:ℝ) 1, supportRead t p q v≤0) ∧
      (∀ t∈Icc (0:ℝ) 1, 0≤supportRead t p q w) := by
  constructor
  · intro t ht
    apply one_sided_support_sign C (supportLinear t p q) p _ γ v hγ hg hmem
    intro z hz
    change supportRead t p q z≤supportRead t p q p
    rw [(source_support_values p q t).1]
    exact (pair_supports_all_parameters C p q hs t ht.1 ht.2 z hz).2
  · intro t ht
    have e := one_sided_support_sign C (-supportLinear t p q) q
      (fun z hz=>by
        change -supportRead t p q z≤ -supportRead t p q q
        rw [(source_support_values p q t).2]
        exact neg_le_neg (pair_supports_all_parameters C p q hs t ht.1 ht.2 z hz).1)
      δ w hδ hd hmem'
    change -supportRead t p q w≤0 at e
    linarith

/-- Constant area on a maximal edge supplies the pair needed for
the inverse normal interval and the complete opposite-midline
section at every anchor. -/
theorem constant_edge_inverse_segment (C : Set P) (hc : IsCompact C)
    (hv : Convex ℝ C) (hint : (interior C).Nonempty)
    (hside : ∀ p∈C,0≤p.1) (hzero : ∀ p∈C,p.1=0→0≤p.2 ∧ p.2≤1)
    (hA : (0,0)∈C) (hB : (0,1)∈C)
    (hmid : volume (reflectedHull C 0 (1/2))=volume (reflectedHull C 0 0))
    (harea : volume (reflectedHull C 0 0)=volume (reflectedHull C 0 1)) :
    ∃ p q : P, p∈C ∧ q∈C ∧ 0<p.1 ∧ 0<q.1 ∧ p.1=q.1 ∧ pairSupports C p q ∧
      ∀ k : ℝ, (0,inverseAnchor p q k)∈C ↔
        slopeNumerator 1 p q/spanHeight p q≤k ∧ k≤slopeNumerator 0 p q/spanHeight p q := by
  obtain ⟨p,hp,q,hq,hp₁,hq₁,he,hs⟩ := normalized_equal_height C hc hv hint hside hzero hA hB hmid harea
  exact ⟨p,q,hp,hq,hp₁,hq₁,he,hs,fun k=>inverse_segment_membership C hv hzero hA hB p q (add_pos hp₁ hq₁) k⟩

/-- For each admissible inverse slope, recover the whole original
body section from the recovered positive-height pair and edge. -/
theorem inverse_slope_section (C : Set P) (hc : IsCompact C) (hv : Convex ℝ C)
    (hside : ∀ p∈C,0≤p.1) (hzero : ∀ p∈C,p.1=0→0≤p.2 ∧ p.2≤1)
    (hA : (0,0)∈C) (hB : (0,1)∈C)
    (p q : P) (hp : p∈C) (hq : q∈C) (hp₁ : 0<p.1) (hq₁ : 0<q.1) (he : p.1=q.1)
    (k : ℝ) (hk : slopeNumerator 1 p q/spanHeight p q≤k ∧ k≤slopeNumerator 0 p q/spanHeight p q) :
    ∃ R : ℝ, p.1≤R ∧
      (∀ x : ℝ, midlinePoint (inverseAnchor p q k) k x∈C ↔ 0≤x ∧ x≤R) ∧
      midlinePoint (inverseAnchor p q k) k R∈frontier C := by
  have ha := (inverse_segment_membership C hv hzero hA hB p q (add_pos hp₁ hq₁) k).mpr hk
  have hm : midlinePoint (inverseAnchor p q k) k p.1∈C := by
    rw [midline_contains_pair_midpoint p q he k]
    exact hv hp hq (by norm_num) (by norm_num) (by norm_num)
  exact midline_section_exact C hc hv hside _ k ha p.1 hp₁ hm

theorem constant_edge_inverse_sections (C : Set P) (hc : IsCompact C)
    (hv : Convex ℝ C) (hint : (interior C).Nonempty)
    (hside : ∀ p∈C,0≤p.1) (hzero : ∀ p∈C,p.1=0→0≤p.2 ∧ p.2≤1)
    (hA : (0,0)∈C) (hB : (0,1)∈C)
    (hmid : volume (reflectedHull C 0 (1/2))=volume (reflectedHull C 0 0))
    (harea : volume (reflectedHull C 0 0)=volume (reflectedHull C 0 1)) :
    ∃ p q : P, p∈C ∧ q∈C ∧ 0<p.1 ∧ 0<q.1 ∧ p.1=q.1 ∧ pairSupports C p q ∧
      ∀ k : ℝ, (0,inverseAnchor p q k)∈C ↔
        (slopeNumerator 1 p q/spanHeight p q≤k ∧ k≤slopeNumerator 0 p q/spanHeight p q) ∧
        ∃ R : ℝ, p.1≤R ∧
          (∀ x : ℝ, midlinePoint (inverseAnchor p q k) k x∈C ↔ 0≤x ∧ x≤R) ∧
          midlinePoint (inverseAnchor p q k) k R∈frontier C := by
  obtain ⟨p,q,hp,hq,hp₁,hq₁,he,hs,hi⟩ := constant_edge_inverse_segment C hc hv hint hside hzero hA hB hmid harea
  refine ⟨p,q,hp,hq,hp₁,hq₁,he,hs,?_⟩
  intro k
  exact ⟨fun h=>⟨(hi k).mp h,inverse_slope_section C hc hv hside hzero hA hB p q hp hq hp₁ hq₁ he k ((hi k).mp h)⟩,
    fun h=>(hi k).mpr h.1⟩

#print axioms inverse_anchor_equiv
#print axioms inverse_segment_membership
#print axioms midline_contains_pair_midpoint
#print axioms midline_section_exact
#print axioms one_sided_support_sign
#print axioms corner_tangent_constraints
#print axioms constant_edge_inverse_segment
#print axioms constant_edge_inverse_sections
#print axioms inverse_slope_section
end CornerInverse
