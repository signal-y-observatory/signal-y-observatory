import FlatAnchorRecovery
import OppositeContactBranch
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace TangentPositiveWitness
open ReflectedAreaConvexity SharedEdgeVertexPair SmoothBalancedSupport BalancedSupportFaces
open FlatAnchorRecovery QuadrilateralEdgeStrip PolygonEqualSupportHeight SmoothAnchorStationarity SmoothMidlineCriterion

theorem centered_closed_pair (C : Set P) (p q : P) (hp : p∈C) (hq : q∈C)
    (hp₁ : 0<p.1) (hq₁ : 0<q.1) (hs : pairSupports C p q)
    (t : ℝ) (ht : 0≤t) (ht' : t≤1) :
    CenteredBalanced C t (edgeSlope p q t) p q := by
  have hD : 0<spanHeight p q := add_pos hp₁ hq₁
  have hread := fun z=>edge_support_read p q z t hD
  have hvals := source_support_values p q t
  have hb : tangentRead (edgeSlope p q t) p+tangentRead (edgeSlope p q t) q=2*t := by
    have he : spanHeight p q*(tangentRead (edgeSlope p q t) p+tangentRead (edgeSlope p q t) q-2*t)=0 := by
      nlinarith only [hvals.1,hvals.2,hread p,hread q]
    have hh := (mul_eq_zero.mp he).resolve_left (ne_of_gt hD)
    linarith
  refine ⟨hp,hq,hb,?_⟩
  intro z hz
  have h := pair_supports_all_parameters C p q hs t ht ht' z hz
  rw [← hvals.2,← hvals.1,hread q,hread p,hread z] at h
  exact ⟨le_of_mul_le_mul_left h.1 hD,le_of_mul_le_mul_left h.2 hD⟩

theorem zero_height_frontier (C : Set P) (hc : IsCompact C)
    (hside : ∀ z∈C,0≤z.1) (p : P) (hp : p∈C) (he : p.1=0) : p∈frontier C := by
  rw [frontier,hc.isClosed.closure_eq]
  refine ⟨hp,?_⟩
  intro hi
  let L := -(LinearMap.fst ℝ ℝ ℝ)
  apply interior_not_max C L ⟨(1,0),by change -(1:ℝ)≠0; norm_num⟩ p hi
  intro z hz
  change -z.1≤ -p.1
  linarith [hside z hz]

/-- At any normalized boundary anchor a unique balanced support pair
has positive transverse heights. If a contact has height zero,
normalize the actual maximal edge on that line. Its shared endpoint
witness gives a positive pair at the same anchor (including endpoints).
The balanced slope is unique even against the original zero-height
alternative, and the original support sites are unique. -/
theorem unique_balanced_positive (C : Set P) (hc : IsCompact C) (hv : Convex ℝ C)
    (hint : (interior C).Nonempty) (hside : ∀ z∈C,0≤z.1) (h0 : (0:P)∈C)
    (hconst : ∃ V : ℝ≥0∞,∀ z∈frontier C,volume (hullAt C z)=V)
    (k : ℝ) (p q : P) (h : BalancedPair C k p q)
    (hsep : tangentRead k q<tangentRead k p)
    (hmax : ∀ z∈C,tangentRead k z=tangentRead k p→z=p)
    (hmin : ∀ z∈C,tangentRead k z=tangentRead k q→z=q) :
    0<p.1 ∧ 0<q.1 := by
  obtain ⟨V,hV⟩ := hconst
  by_contra hn
  have hnot : ∃ z∈C,z.1=0 ∧ z.2≠0 := by
    have hbad : p.1≤0 ∨ q.1≤0 := by
      by_cases hp : 0<p.1
      · exact Or.inr (le_of_not_gt (fun hq=>hn ⟨hp,hq⟩))
      · exact Or.inl (le_of_not_gt hp)
    have hbal := h.2.2.1
    rcases hbad with hn|hn
    · have hp0 : p.1=0 := le_antisymm hn (hside p h.1)
      refine ⟨p,h.1,hp0,?_⟩
      intro hp₂
      have e : p=0 := Prod.ext hp0 hp₂
      rw [e,map_zero] at hsep hbal
      linarith
    · have hq0 : q.1=0 := le_antisymm hn (hside q h.2.1)
      refine ⟨q,h.2.1,hq0,?_⟩
      intro hq₂
      have e : q=0 := Prod.ext hq0 hq₂
      rw [e,map_zero] at hsep hbal
      linarith
  let S := C ∩ {z : P | z.1=0}
  have hS : IsCompact S := hc.inter_right (isClosed_eq continuous_fst continuous_const)
  have hS0 : (0:P)∈S := ⟨h0,rfl⟩
  have hnS : S.Nonempty := ⟨0,hS0⟩
  obtain ⟨a,ha⟩ := (hS.image continuous_snd).exists_isLeast (hnS.image Prod.snd)
  obtain ⟨b,hb⟩ := (hS.image continuous_snd).exists_isGreatest (hnS.image Prod.snd)
  obtain ⟨A,hA,hAa⟩ := ha.1
  obtain ⟨B,hB,hBb⟩ := hb.1
  have hAeq : A=(0,a) := Prod.ext hA.2 hAa
  have hBeq : B=(0,b) := Prod.ext hB.2 hBb
  have haC : (0,a)∈C := hAeq ▸ hA.1
  have hbC : (0,b)∈C := hBeq ▸ hB.1
  have ha0 : a≤0 := ha.2 ⟨0,hS0,rfl⟩
  have hb0 : 0≤b := hb.2 ⟨0,hS0,rfl⟩
  have hab : a<b := by
    by_contra! hh
    obtain ⟨z,hz,hz₁,hz₂⟩ := hnot
    have hzS : z∈S := ⟨hz,hz₁⟩
    have hzlo := ha.2 ⟨z,hzS,rfl⟩
    have hzhi := hb.2 ⟨z,hzS,rfl⟩
    exact hz₂ (by linarith)
  let d := b-a
  have hd : 0<d := sub_pos.mpr hab
  let u : P := (1,0)
  let v : P := (0,d)
  have hdet : u.1*v.2-u.2*v.1≠0 := by change 1*d-0*0≠0; simpa using ne_of_gt hd
  let f := diagonalPlacement (0,a) u v hdet
  have hf (z : P) : f z=(z.1,a+d*z.2) := by
    unfold f; rw [diagonalPlacement_formula]
    apply Prod.ext <;> simp [u,v,smul_eq_mul,mul_comm]
  let D := f.symm '' C
  have hDc : IsCompact D := hc.image (affine_continuous f.symm)
  have hDv : Convex ℝ D := hv.affine_image f.symm.toAffineMap
  have hDi : (interior D).Nonempty := by
    have e : (affineHomeo f.symm) '' interior C=interior D := (affineHomeo f.symm).image_interior C
    rw [← e]; exact hint.image _
  have hmem (z : P) (hz : z∈D) : f z∈C := by
    obtain ⟨w,hw,rfl⟩ := hz
    simpa using hw
  have hDside (z : P) (hz : z∈D) : 0≤z.1 := by
    have h := hside (f z) (hmem z hz); rw [hf] at h; exact h
  have hzero (z : P) (hz : z∈D) (hz0 : z.1=0) : 0≤z.2 ∧ z.2≤1 := by
    have hzS : f z∈S := by
      refine ⟨hmem z hz,?_⟩; rw [hf]; exact hz0
    have hl := ha.2 ⟨f z,hzS,rfl⟩
    have hu := hb.2 ⟨f z,hzS,rfl⟩
    rw [hf] at hl hu
    change a≤a+d*z.2 at hl
    change a+d*z.2≤b at hu
    refine ⟨nonneg_of_mul_nonneg_right (by linarith : 0≤d*z.2) hd,?_⟩
    apply le_of_mul_le_mul_left _ hd
    unfold d at *; linarith
  have hf0 : f (0,0)=(0,a) := by rw [hf]; simp
  have hf1 : f (0,1)=(0,b) := by rw [hf]; simp [d]
  have hA' : (0,0)∈D := ⟨(0,a),haC,by rw [← hf0,f.symm_apply_apply]⟩
  have hB' : (0,1)∈D := ⟨(0,b),hbC,by rw [← hf1,f.symm_apply_apply]⟩
  have hfedge (s : ℝ) (hs : 0≤s) (hs' : s≤1) : f (0,s)∈frontier C := by
    have hz : (0,s)∈D := by
      have e := hDv hA' hB' (sub_nonneg.mpr hs') hs (show (1-s)+s=1 by ring)
      simpa using e
    apply zero_height_frontier C hc hside _ (hmem _ hz)
    rw [hf]
  have hvol (s : ℝ) (hs : 0≤s) (hs' : s≤1) :
      volume (reflectedHull D 0 s)=ENNReal.ofReal |LinearMap.det f.symm.linear.toLinearMap| * V := by
    have e := affine_hullAt f.symm C (f (0,s))
    rw [f.symm_apply_apply] at e
    change f.symm '' hullAt C (f (0,s))=hullAt D (0,s) at e
    rw [show reflectedHull D 0 s=hullAt D (0,s) by simp [reflectedHull,horizontalAnchor,hullAt]]
    rw [← e,affine_volume,hV _ (hfedge s hs hs')]
  have hm := (hvol (1/2) (by norm_num) (by norm_num)).trans (hvol 0 (by norm_num) (by norm_num)).symm
  have harea := (hvol 0 (by norm_num) (by norm_num)).trans (hvol 1 (by norm_num) (by norm_num)).symm
  obtain ⟨r,hr,s,hs,hr₁,hs₁,_,hRs⟩ := normalized_equal_height D hDc hDv hDi hDside hzero hA' hB' hm harea
  let t := -a/d
  have ht : 0≤t := div_nonneg (by linarith) hd.le
  have ht' : t≤1 := (div_le_one hd).mpr (by unfold d; linarith)
  have hnew := centered_closed_pair D r s hr hs hr₁ hs₁ hRs t ht ht'
  have hread (z : P) : tangentRead k (f z)=a+d*tangentRead (k/d) z := by
    rw [hf]
    change a+d*z.2-k*z.1=a+d*(z.2-k/d*z.1)
    field_simp
    ring
  let P' := f.symm p
  let Q' := f.symm q
  have hP' : P'∈D := ⟨p,h.1,rfl⟩
  have hQ' : Q'∈D := ⟨q,h.2.1,rfl⟩
  have hp' : f P'=p := f.apply_symm_apply p
  have hq' : f Q'=q := f.apply_symm_apply q
  have hbal' : tangentRead (k/d) P'+tangentRead (k/d) Q'=2*t := by
    have hb := h.2.2.1
    rw [← hp',← hq',hread,hread] at hb
    have htD : t*d= -a := by unfold t; field_simp
    have e : d*(tangentRead (k/d) P'+tangentRead (k/d) Q'-2*t)=0 := by nlinarith only [hb,htD]
    have ee := (mul_eq_zero.mp e).resolve_left (ne_of_gt hd)
    linarith
  have hOld : CenteredBalanced D t (k/d) P' Q' := by
    refine ⟨hP',hQ',hbal',?_⟩
    intro z hz
    have hb := h.2.2.2 (f z) (hmem z hz)
    rw [← hp',← hq',hread,hread,hread] at hb
    refine ⟨le_of_mul_le_mul_left (by linarith [hb.1]) hd,le_of_mul_le_mul_left (by linarith [hb.2]) hd⟩
  have hk := centered_slope_unique D hDside t (edgeSlope r s t) (k/d) r s P' Q' hr₁ hs₁ hnew hOld
  rw [hk] at hnew
  have hfr : f r=p := by
    apply hmax _ (hmem r hr)
    rw [← hp',hread,hread]
    have h₁ := (hOld.2.2.2 r hr).2
    have h₂ := (hnew.2.2.2 P' hP').2
    rw [le_antisymm h₁ h₂]
  have hfs : f s=q := by
    apply hmin _ (hmem s hs)
    rw [← hq',hread,hread]
    have h₁ := (hOld.2.2.2 s hs).1
    have h₂ := (hnew.2.2.2 Q' hQ').1
    rw [le_antisymm h₂ h₁]
  apply hn
  constructor
  · rw [← hfr,hf]; exact hr₁
  · rw [← hfs,hf]; exact hs₁

/-- Having recovered the positive witnesses, the existing area
stationarity proof applies to the actual regular path through the
anchor, even without strict convexity. -/
theorem unique_balanced_tangent_stationarity (C : Set P) (hc : IsCompact C) (hv : Convex ℝ C)
    (hint : (interior C).Nonempty) (hside : ∀ z∈C,0≤z.1) (h0 : (0:P)∈C)
    (hconst : ∃ V : ℝ≥0∞,∀ z∈frontier C,volume (hullAt C z)=V)
    (k : ℝ) (p q : P) (h : BalancedPair C k p q)
    (hsep : tangentRead k q<tangentRead k p)
    (hmax : ∀ z∈C,tangentRead k z=tangentRead k p→z=p)
    (hmin : ∀ z∈C,tangentRead k z=tangentRead k q→z=q)
    (γ : ℝ→P) (hg : γ 0=0) (hd : HasDerivAt γ (0,1) 0)
    (hfront : ∀ t,γ t∈frontier C) : p.1=q.1 := by
  obtain ⟨hp,hq⟩ := unique_balanced_positive C hc hv hint hside h0 hconst k p q h hsep hmax hmin
  obtain ⟨V,hV⟩ := hconst
  have harea : ∀ᶠ t in 𝓝 (0:ℝ), anchorArea C (γ t)=anchorArea C 0 := by
    apply Eventually.of_forall
    intro t
    unfold anchorArea; rw [hV _ (hfront t),← hg,hV _ (hfront 0)]
  exact tangent_stationarity C hc hv p q h.1 h.2.1 hp hq hside
    (balanced_support_witness C k p q hp hq h) γ hg hd harea

#print axioms centered_closed_pair
#print axioms zero_height_frontier
#print axioms unique_balanced_positive
#print axioms unique_balanced_tangent_stationarity
end TangentPositiveWitness
