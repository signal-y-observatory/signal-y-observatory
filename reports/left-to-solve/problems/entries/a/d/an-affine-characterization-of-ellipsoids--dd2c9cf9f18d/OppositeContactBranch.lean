import CornerInverse
import QuadrilateralEdgeStrip
open Set MeasureTheory
open scoped Topology ENNReal
namespace OppositeContactBranch
open ReflectedAreaConvexity SharedEdgeVertexPair PolygonEqualSupportHeight CornerInverse QuadrilateralEdgeStrip

/-- The recovered chord is at least twice the original normalized
edge length. This uses the actual upper reading at the other edge
endpoint, rather than a width estimate. -/
theorem chord_length_lower (C : Set P) (p q : P) (hp : 0<p.1)
    (he : p.1=q.1) (hs : pairSupports C p q) (hB : (0,1)∈C) :
    2≤p.2-q.2 := by
  have h := (hs 0 (by simp) (0,1) hB).2
  unfold supportRead spanHeight slopeNumerator upperNumerator at h
  change (p.1+q.1)*1-(p.2+q.2-2*0)*0≤q.1*p.2-p.1*q.2+2*0*p.1 at h
  rw [← he] at h
  apply le_of_mul_le_mul_left _ hp
  nlinarith only [h]

/-- The same support strip bounds every chord parallel to the
original paired chord, not just the chosen one. -/
theorem parallel_chord_upper (C : Set P) (p q z w : P)
    (hp : 0<p.1) (he : p.1=q.1) (hs : pairSupports C p q)
    (hz : z∈C) (hw : w∈C) (hzw : z.1=w.1) : z.2-w.2≤p.2-q.2 := by
  have hu := (hs 0 (by simp) z hz).2
  have hl := (hs 0 (by simp) w hw).1
  unfold supportRead spanHeight slopeNumerator upperNumerator at hu hl
  rw [← he] at hu hl
  rw [hzw] at hu
  apply le_of_mul_le_mul_left _ hp
  nlinarith only [hu,hl]

/-- A site with maximal first coordinate is an actual boundary
site, not an interior sample. -/
theorem max_first_frontier (C : Set P) (hc : IsCompact C) (z : P)
    (hz : z∈C) (hmax : ∀ w∈C,w.1≤z.1) : z∈frontier C := by
  rw [frontier,hc.isClosed.closure_eq]
  refine ⟨hz,?_⟩
  intro hin
  have hcon : Continuous (fun s : ℝ=>z+((s,0):P)) := by fun_prop
  have hn : {s : ℝ | z+((s,0):P)∈interior C}∈𝓝 (0:ℝ) :=
    (isOpen_interior.preimage hcon).mem_nhds (by change z+((0,0):P)∈interior C; rw [show ((0,0):P)=0 by rfl,add_zero]; exact hin)
  obtain ⟨ε,hε,hball⟩ := Metric.eventually_nhds_iff.mp hn
  have hb : dist (ε/2) 0<ε := by rw [Real.dist_eq,sub_zero,abs_of_pos (by linarith)]; linarith
  have he := hmax _ (interior_subset (hball hb))
  change z.1+ε/2≤z.1 at he
  linarith

/-- If the common chord were on the far support line, reverse
the actual edge chart. Its normalized chord lengths are at most
one, whereas area equality would demand a chord of length two.
This rules out the collapsed opposite-contact case under the
original boundary-area hypothesis. -/
theorem paired_chord_not_far_support (C : Set P) (hc : IsCompact C)
    (hv : Convex ℝ C) (hint : (interior C).Nonempty)
    (hB : (0,1)∈C) (p q : P) (hp : p∈C) (hq : q∈C)
    (hp₁ : 0<p.1) (he : p.1=q.1) (hs : pairSupports C p q)
    (hconst : ∃ V : ℝ≥0∞, ∀ z∈frontier C,volume (hullAt C z)=V) :
    ∃ z∈C,p.1<z.1 := by
  by_contra! hfar
  obtain ⟨V,hV⟩ := hconst
  let d := p.2-q.2
  have hd : 0<d := by have h := chord_length_lower C p q hp₁ he hs hB; unfold d; linarith
  let u : P := (-1,0)
  let v : P := (0,d)
  have hdet : u.1*v.2-u.2*v.1≠0 := by change -1*d-0*0≠0; norm_num; exact ne_of_gt hd
  let f := diagonalPlacement q u v hdet
  have hf (z : P) : f z=(q.1-z.1,q.2+d*z.2) := by
    unfold f
    rw [diagonalPlacement_formula]
    apply Prod.ext <;> simp [u,v,smul_eq_mul] <;> ring
  let D := f.symm '' C
  have hDc : IsCompact D := hc.image (affine_continuous f.symm)
  have hDv : Convex ℝ D := hv.affine_image f.symm.toAffineMap
  have hDi : (interior D).Nonempty := by
    have e : (affineHomeo f.symm) '' interior C=interior D := (affineHomeo f.symm).image_interior C
    rw [← e]; exact hint.image _
  have hmem (z : P) (hz : z∈D) : f z∈C := by
    obtain ⟨w,hw,rfl⟩ := hz
    simpa using hw
  have hside (z : P) (hz : z∈D) : 0≤z.1 := by
    have h := hfar (f z) (hmem z hz)
    rw [hf] at h
    change q.1-z.1≤p.1 at h
    linarith
  have hzero (z : P) (hz : z∈D) (hz0 : z.1=0) : 0≤z.2 ∧ z.2≤1 := by
    have hx : (f z).1=q.1 := by rw [hf,hz0]; simp
    have hu := parallel_chord_upper C p q (f z) q hp₁ he hs (hmem z hz) hq hx
    rw [hf] at hu
    change q.2+d*z.2-q.2≤p.2-q.2 at hu
    have hu' : z.2≤1 := by
      apply le_of_mul_le_mul_left _ hd
      change d*z.2≤d*1
      unfold d at *; linarith
    -- q is the lower contact of the support strip through p,q;
    -- the source read at f z bounds it from below, not merely a chord length.
    have hread := (hs 0 (by simp) (f z) (hmem z hz)).1
    rw [← (source_support_values p q 0).2] at hread
    unfold supportRead at hread
    rw [hx] at hread
    have hlow : q.2≤(f z).2 := by
      apply le_of_mul_le_mul_left _ (show 0<spanHeight p q by unfold spanHeight; linarith)
      linarith only [hread]
    rw [hf] at hlow
    change q.2≤q.2+d*z.2 at hlow
    exact ⟨nonneg_of_mul_nonneg_right (by linarith : 0≤d*z.2) hd,hu'⟩
  have hf0 : f (0,0)=q := by rw [hf]; simp
  have hf1 : f (0,1)=p := by rw [hf]; apply Prod.ext <;> simp [d,he]
  have hA' : (0,0)∈D := ⟨q,hq,by rw [← hf0,f.symm_apply_apply]⟩
  have hB' : (0,1)∈D := ⟨p,hp,by rw [← hf1,f.symm_apply_apply]⟩
  have hfedge (t : ℝ) (ht : 0≤t) (ht' : t≤1) : f (0,t)∈frontier C := by
    have hz : (0,t)∈D := by
      have h := hDv hA' hB' (sub_nonneg.mpr ht') ht (show (1-t)+t=1 by ring)
      simpa using h
    apply max_first_frontier C hc _ (hmem _ hz)
    intro w hw
    rw [hf]; change w.1≤q.1-0
    linarith [hfar w hw]
  have hvol (t : ℝ) (ht : 0≤t) (ht' : t≤1) :
      volume (reflectedHull D 0 t)=ENNReal.ofReal |LinearMap.det f.symm.linear.toLinearMap| * V := by
    have e := affine_hullAt f.symm C (f (0,t))
    rw [f.symm_apply_apply] at e
    change f.symm '' hullAt C (f (0,t))=hullAt D (0,t) at e
    rw [show reflectedHull D 0 t=hullAt D (0,t) by simp [reflectedHull,horizontalAnchor,hullAt]]
    rw [← e,affine_volume,hV _ (hfedge t ht ht')]
  have hm := (hvol (1/2) (by norm_num) (by norm_num)).trans (hvol 0 (by norm_num) (by norm_num)).symm
  have ha := (hvol 0 (by norm_num) (by norm_num)).trans (hvol 1 (by norm_num) (by norm_num)).symm
  obtain ⟨a,haD,b,hbD,ha₁,hb₁,hab,hs'⟩ := normalized_equal_height D hDc hDv hDi hside hzero hA' hB' hm ha
  have hlong := chord_length_lower D a b ha₁ hab hs' hB'
  have hx : (f a).1=(f b).1 := by rw [hf,hf,hab]
  have hu := parallel_chord_upper C p q (f a) (f b) hp₁ he hs (hmem _ haD) (hmem _ hbD) hx
  rw [hf,hf] at hu
  change q.2+d*a.2-(q.2+d*b.2)≤p.2-q.2 at hu
  have hshort : a.2-b.2≤1 := by
    apply le_of_mul_le_mul_left _ hd
    change d*(a.2-b.2)≤d*1
    unfold d at *; nlinarith only [hu]
  linarith

/-- A line through the midpoint of the recovered chord continues
strictly beyond it whenever an original site has greater transverse
height. The witness is a convex mixture of that site and an actual
point of the chord. -/
theorem midline_strict_extension (C : Set P) (hv : Convex ℝ C)
    (p q z : P) (hp : p∈C) (hq : q∈C) (hz : z∈C)
    (he : p.1=q.1) (hd : q.2<p.2) (hzgt : p.1<z.1) (k : ℝ) :
    ∃ x : ℝ, p.1<x ∧ midlinePoint (inverseAnchor p q k) k x∈C := by
  let t := inverseAnchor p q k
  let e := t+k*z.1-z.2
  let d := (p.2-q.2)/2
  have hd₀ : 0<d := by unfold d; linarith
  let b := d/(|e|+1)
  have hb : 0<b := div_pos hd₀ (by positivity)
  have hbe : b*(|e|+1)=d := by unfold b; field_simp
  have hsmall : |b*e|≤d := by
    rw [abs_mul,abs_of_pos hb]
    nlinarith only [hbe,hb.le]
  change |b*e|≤(p.2-q.2)/2 at hsmall
  let w : P := (p.1,(p.2+q.2)/2+b*e)
  have hwlo : q.2≤w.2 := by change q.2≤(p.2+q.2)/2+b*e; linarith [ (abs_le.mp hsmall).1 ]
  have hwhi : w.2≤p.2 := by change (p.2+q.2)/2+b*e≤p.2; linarith [(abs_le.mp hsmall).2]
  let a := (w.2-q.2)/(p.2-q.2)
  have ha : 0≤a := div_nonneg (by linarith) (by linarith)
  have ha₁ : a≤1 := (div_le_one (by linarith : 0<p.2-q.2)).mpr (by linarith)
  have haeq : a*(p.2-q.2)=w.2-q.2 := by unfold a; exact div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr hd))
  have hw : w∈C := by
    have hm := hv hp hq ha (sub_nonneg.mpr ha₁) (show a+(1-a)=1 by ring)
    have eq : a • p+(1-a) • q=w := by
      apply Prod.ext
      · change a*p.1+(1-a)*q.1=p.1; rw [← he]; ring
      · change a*p.2+(1-a)*q.2=w.2; nlinarith only [haeq]
    rwa [eq] at hm
  let α := 1/(1+b)
  let β := b/(1+b)
  have hden : 0<1+b := by linarith
  have hα : 0≤α := div_nonneg zero_le_one hden.le
  have hβ : 0<β := div_pos hb hden
  have hsum : α+β=1 := by unfold α β; rw [← add_div]; exact div_self (ne_of_gt hden)
  have hβeq : α*b=β := by unfold α β; ring
  let x := α*p.1+β*z.1
  have hx : p.1<x := by unfold x; nlinarith only [mul_pos hβ (sub_pos.mpr hzgt),congrArg (fun r : ℝ=>r*p.1) hsum]
  have hm0 : t+k*p.1=(p.2+q.2)/2 := by unfold t inverseAnchor spanHeight; rw [← he]; ring
  have eq : α • w+β • z=midlinePoint t k x := by
    apply Prod.ext
    · rfl
    · change α*((p.2+q.2)/2+b*e)+β*z.2=t+k*(α*p.1+β*z.1)
      rw [← hm0]
      calc
        _ = α*(t+k*p.1)+(α*b)*e+β*z.2 := by ring
        _ = α*(t+k*p.1)+β*(t+k*z.1-z.2)+β*z.2 := by rw [hβeq]
        _ = (α+β)*t+k*(α*p.1+β*z.1) := by ring
        _ = _ := by rw [hsum,one_mul]
  have hm := hv hw hz hα hβ.le hsum
  exact ⟨x,hx,eq ▸ hm⟩

/-- Full constant reflected area prevents every opposite contact
from collapsing to the pair midpoint. All assigned balanced
lines have a genuinely farther original boundary point. -/
theorem actual_opposite_contacts_strict (C : Set P) (hc : IsCompact C)
    (hv : Convex ℝ C) (hint : (interior C).Nonempty)
    (hside : ∀ z∈C,0≤z.1) (hzero : ∀ z∈C,z.1=0→0≤z.2 ∧ z.2≤1)
    (hA : (0,0)∈C) (hB : (0,1)∈C)
    (p q : P) (hp : p∈C) (hq : q∈C) (hp₁ : 0<p.1) (hq₁ : 0<q.1)
    (he : p.1=q.1) (hs : pairSupports C p q)
    (hconst : ∃ V : ℝ≥0∞, ∀ z∈frontier C,volume (hullAt C z)=V)
    (k : ℝ) (hk : slopeNumerator 1 p q/spanHeight p q≤k ∧ k≤slopeNumerator 0 p q/spanHeight p q) :
    ∃ R : ℝ, p.1<R ∧
      (∀ x : ℝ, midlinePoint (inverseAnchor p q k) k x∈C ↔ 0≤x ∧ x≤R) ∧
      midlinePoint (inverseAnchor p q k) k R∈frontier C := by
  obtain ⟨z,hz,hgt⟩ := paired_chord_not_far_support C hc hv hint hB p q hp hq hp₁ he hs hconst
  have hd : q.2<p.2 := by linarith [chord_length_lower C p q hp₁ he hs hB]
  obtain ⟨x,hx,hxm⟩ := midline_strict_extension C hv p q z hp hq hz he hd hgt k
  obtain ⟨R,hR,hbounds,hfront⟩ := inverse_slope_section C hc hv hside hzero hA hB p q hp hq hp₁ hq₁ he k hk
  exact ⟨R,hx.trans_le ((hbounds x).mp hxm).2,hbounds,hfront⟩

/-- The farther opposite contacts for distinct slopes are distinct.
The only intersection of two different midpoint lines is the
paired midpoint, already excluded by constant area. -/
theorem strict_opposite_contact_injective (p q : P) (he : p.1=q.1)
    (k l R S : ℝ) (hR : p.1<R)
    (h : midlinePoint (inverseAnchor p q k) k R=
      midlinePoint (inverseAnchor p q l) l S) : k=l := by
  have hx := congrArg Prod.fst h
  change R=S at hx
  have hy := congrArg Prod.snd h
  change inverseAnchor p q k+k*R=inverseAnchor p q l+l*S at hy
  rw [← hx] at hy
  unfold inverseAnchor spanHeight at hy
  rw [← he] at hy
  have e : (k-l)*(R-p.1)=0 := by nlinarith only [hy]
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (ne_of_gt (sub_pos.mpr hR)))

#print axioms chord_length_lower
#print axioms parallel_chord_upper
#print axioms max_first_frontier
#print axioms paired_chord_not_far_support
#print axioms midline_strict_extension
#print axioms actual_opposite_contacts_strict
#print axioms strict_opposite_contact_injective
end OppositeContactBranch
