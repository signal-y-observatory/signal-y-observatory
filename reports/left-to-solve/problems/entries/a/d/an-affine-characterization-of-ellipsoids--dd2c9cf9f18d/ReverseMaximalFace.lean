import FullOppositeLocus
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace ReverseMaximalFace
open ReflectedAreaConvexity SharedEdgeVertexPair QuadrilateralEdgeStrip SmoothBalancedSupport
open FlatAnchorRecovery TangentPositiveWitness FullOppositeLocus CornerInverse PolygonEqualSupportHeight
abbrev P := ReflectedAreaConvexity.P

noncomputable def farOrdinate (p q : P) (R k : ℝ) : ℝ :=
  (p.2+q.2)/2+(R-p.1)*k

theorem far_ordinate_formula (p q : P) (he : p.1=q.1) (R k : ℝ) :
    midlinePoint (inverseAnchor p q k) k R=(R,farOrdinate p q R k) := by
  apply Prod.ext
  · rfl
  · change inverseAnchor p q k+k*R=farOrdinate p q R k
    unfold inverseAnchor spanHeight farOrdinate; rw [← he]; ring

theorem far_ordinate_interval (p q : P) (R : ℝ)
    (hR : p.1<R) (y : ℝ) :
    (∃ k∈Icc (edgeSlope p q 1) (edgeSlope p q 0),y=farOrdinate p q R k) ↔
      farOrdinate p q R (edgeSlope p q 1)≤y ∧ y≤farOrdinate p q R (edgeSlope p q 0) := by
  have hd : 0<R-p.1 := sub_pos.mpr hR
  constructor
  · rintro ⟨k,hk,rfl⟩
    unfold farOrdinate
    exact ⟨by nlinarith only [mul_le_mul_of_nonneg_left hk.1 hd.le],
      by nlinarith only [mul_le_mul_of_nonneg_left hk.2 hd.le]⟩
  · rintro ⟨hl,hu⟩
    let k := (y-(p.2+q.2)/2)/(R-p.1)
    have hk : k*(R-p.1)=y-(p.2+q.2)/2 := by unfold k; exact div_mul_cancel₀ _ (ne_of_gt hd)
    refine ⟨k,⟨?_,?_⟩,?_⟩
    · apply le_of_mul_le_mul_right _ hd
      rw [hk]
      unfold farOrdinate at hl
      nlinarith only [hl]
    · apply le_of_mul_le_mul_right _ hd
      rw [hk]
      unfold farOrdinate at hu
      nlinarith only [hu]
    · unfold farOrdinate; nlinarith only [hk]

/-- Reverse the maximal far face. The same positive-height pair
is recovered at an interior original slope, and the reverse
straight-locus theorem recovers the entire near boundary.
This proves that the previously assigned far segment is the
whole actual maximal far face, not a proper subsegment. -/
theorem reverse_maximal_face (C : Set P) (hc : IsCompact C)
    (hv : Convex ℝ C) (hint : (interior C).Nonempty)
    (hside : ∀ z∈C,0≤z.1) (hzero : ∀ z∈C,z.1=0→0≤z.2 ∧ z.2≤1)
    (hA : (0,0)∈C) (hB : (0,1)∈C)
    (hconst : ∃ V : ℝ≥0∞,∀ z∈frontier C,volume (hullAt C z)=V)
    (p q : P) (hp : p∈C) (hq : q∈C) (hp₁ : 0<p.1) (hq₁ : 0<q.1)
    (he : p.1=q.1) (hs : pairSupports C p q) :
    ∃ R : ℝ, p.1<R ∧ (∀ z∈C,z.1≤R) ∧
      ∀ y : ℝ, (R,y)∈C ↔
        farOrdinate p q R (edgeSlope p q 1)≤y ∧ y≤farOrdinate p q R (edgeSlope p q 0) := by
  obtain ⟨R,hR,hcap,hcontacts⟩ := opposite_locus_straight C hc hv hint hside hzero hA hB hconst p q hp hq hp₁ hq₁ he hs
  obtain ⟨V,hV⟩ := hconst
  let lo := edgeSlope p q 1
  let hi := edgeSlope p q 0
  have hD0 : 0<spanHeight p q := add_pos hp₁ hq₁
  have hlope : lo<hi := by
    unfold lo hi edgeSlope
    apply (div_lt_div_iff_of_pos_right hD0).mpr
    unfold slopeNumerator; linarith
  have hupper (k : ℝ) (hk : k∈Icc lo hi) : (R,farOrdinate p q R k)∈C := by
    have h := frontier_subset_closure ((hcontacts k hk).1)
    rw [hc.isClosed.closure_eq,far_ordinate_formula p q he R k] at h
    exact h
  let S := C ∩ {z : P | z.1=R}
  have hS : IsCompact S := hc.inter_right (isClosed_eq continuous_fst continuous_const)
  have hSlo : (R,farOrdinate p q R lo)∈S := ⟨hupper lo ⟨le_rfl,hlope.le⟩,rfl⟩
  have hShi : (R,farOrdinate p q R hi)∈S := ⟨hupper hi ⟨hlope.le,le_rfl⟩,rfl⟩
  have hnS : S.Nonempty := ⟨_,hSlo⟩
  obtain ⟨a,ha⟩ := (hS.image continuous_snd).exists_isLeast (hnS.image Prod.snd)
  obtain ⟨b,hb⟩ := (hS.image continuous_snd).exists_isGreatest (hnS.image Prod.snd)
  obtain ⟨A,hAs,hAa⟩ := ha.1
  obtain ⟨B,hBs,hBb⟩ := hb.1
  have hAeq : A=(R,a) := Prod.ext hAs.2 hAa
  have hBeq : B=(R,b) := Prod.ext hBs.2 hBb
  have haC : (R,a)∈C := hAeq ▸ hAs.1
  have hbC : (R,b)∈C := hBeq ▸ hBs.1
  have hlow : a≤farOrdinate p q R lo := ha.2 ⟨_,hSlo,rfl⟩
  have hhigh : farOrdinate p q R hi≤b := hb.2 ⟨_,hShi,rfl⟩
  have hab : a<b := by
    have hh := mul_pos (sub_pos.mpr hR) (sub_pos.mpr hlope)
    unfold farOrdinate at hlow hhigh
    nlinarith only [hh,hlow,hhigh]
  let d := b-a
  have hd : 0<d := sub_pos.mpr hab
  let u : P := (-1,0)
  let v : P := (0,d)
  have hdet : u.1*v.2-u.2*v.1≠0 := by change -1*d-0*0≠0; norm_num; exact ne_of_gt hd
  let f := diagonalPlacement (R,a) u v hdet
  have hf (z : P) : f z=(R-z.1,a+d*z.2) := by
    unfold f; rw [diagonalPlacement_formula]
    apply Prod.ext <;> simp [u,v,smul_eq_mul] <;> ring
  let D := f.symm '' C
  have hDc : IsCompact D := hc.image (affine_continuous f.symm)
  have hDv : Convex ℝ D := hv.affine_image f.symm.toAffineMap
  have hDi : (interior D).Nonempty := by
    have e : (affineHomeo f.symm) '' interior C=interior D := (affineHomeo f.symm).image_interior C
    rw [← e]; exact hint.image _
  have hmem (z : P) (hz : z∈D) : f z∈C := by
    obtain ⟨w,hw,rfl⟩ := hz; simpa using hw
  have hDside (z : P) (hz : z∈D) : 0≤z.1 := by
    have h := hcap (f z) (hmem z hz); rw [hf] at h; change R-z.1≤R at h; linarith
  have hDcap (z : P) (hz : z∈D) : z.1≤R := by
    have h := hside (f z) (hmem z hz); rw [hf] at h; change 0≤R-z.1 at h; linarith
  have hDzero (z : P) (hz : z∈D) (hz0 : z.1=0) : 0≤z.2 ∧ z.2≤1 := by
    have hzS : f z∈S := by
      refine ⟨hmem z hz,?_⟩
      rw [hf,hz0]; simp
    have hl := ha.2 ⟨f z,hzS,rfl⟩
    have hu := hb.2 ⟨f z,hzS,rfl⟩
    rw [hf] at hl hu
    change a≤a+d*z.2 at hl
    change a+d*z.2≤b at hu
    refine ⟨nonneg_of_mul_nonneg_right (by linarith : 0≤d*z.2) hd,?_⟩
    apply le_of_mul_le_mul_left _ hd
    unfold d at *; linarith
  have hf0 : f (0,0)=(R,a) := by rw [hf]; simp
  have hf1 : f (0,1)=(R,b) := by rw [hf]; simp [d]
  have hA' : (0,0)∈D := ⟨(R,a),haC,by rw [← hf0,f.symm_apply_apply]⟩
  have hB' : (0,1)∈D := ⟨(R,b),hbC,by rw [← hf1,f.symm_apply_apply]⟩
  have hDC : f '' D=C := by unfold D; rw [image_image]; simp
  have hFfront : (affineHomeo f) '' frontier D=frontier C := by
    rw [(affineHomeo f).image_frontier]; change frontier (f '' D)=_; rw [hDC]
  have hDconst : ∃ V : ℝ≥0∞,∀ z∈frontier D,volume (hullAt D z)=V := by
    refine ⟨ENNReal.ofReal |LinearMap.det f.symm.linear.toLinearMap| * V,?_⟩
    intro z hz
    have hfz : f z∈frontier C := by rw [← hFfront]; exact ⟨z,hz,rfl⟩
    have e := affine_hullAt f.symm C (f z)
    rw [f.symm_apply_apply] at e
    change f.symm '' hullAt C (f z)=hullAt D z at e
    rw [← e,affine_volume,hV _ hfz]
  obtain ⟨VD,hVD⟩ := hDconst
  have hvol (s : ℝ) (hs : 0≤s) (hs' : s≤1) : volume (reflectedHull D 0 s)=VD := by
    have hz : (0,s)∈D := by
      have e := hDv hA' hB' (sub_nonneg.mpr hs') hs (show (1-s)+s=1 by ring)
      simpa using e
    rw [show reflectedHull D 0 s=hullAt D (0,s) by simp [reflectedHull,horizontalAnchor,hullAt]]
    exact hVD _ (zero_height_frontier D hDc hDside _ hz rfl)
  have hm := (hvol (1/2) (by norm_num) (by norm_num)).trans (hvol 0 (by norm_num) (by norm_num)).symm
  have harea := (hvol 0 (by norm_num) (by norm_num)).trans (hvol 1 (by norm_num) (by norm_num)).symm
  obtain ⟨r,hr,s,hs',hr₁,hs₁,hrs,hRs⟩ := normalized_equal_height D hDc hDv hDi hDside hDzero hA' hB' hm harea
  let k₀ := edgeSlope p q (1/2)
  have hk₀ : k₀∈Icc lo hi := by
    unfold k₀ lo hi edgeSlope
    constructor <;> apply (div_le_div_iff_of_pos_right hD0).mpr <;> unfold slopeNumerator <;> linarith
  let y₀ := farOrdinate p q R k₀
  have hy₀C : (R,y₀)∈C := hupper k₀ hk₀
  have hy₀S : (R,y₀)∈S := ⟨hy₀C,rfl⟩
  let t := (y₀-a)/d
  have ht : 0≤t := div_nonneg (sub_nonneg.mpr (ha.2 ⟨_,hy₀S,rfl⟩)) hd.le
  have ht' : t≤1 := (div_le_one hd).mpr (by unfold d; linarith [hb.2 ⟨_,hy₀S,rfl⟩])
  have htD : d*t=y₀-a := by unfold t; rw [mul_comm]; exact div_mul_cancel₀ _ (ne_of_gt hd)
  obtain ⟨hOld,hmax,hmin⟩ := shared_pair_centered C p q hp hq hp₁ hq₁ hs (1/2) (by norm_num) (by norm_num)
  have hread (k : ℝ) (z : P) : tangentRead k (f z)=a-k*R+d*tangentRead (-k/d) z := by
    rw [hf]
    change a+d*z.2-k*(R-z.1)=a-k*R+d*(z.2-(-k/d)*z.1)
    field_simp
    ring
  let P' := f.symm p
  let Q' := f.symm q
  have hP' : P'∈D := ⟨p,hp,rfl⟩
  have hQ' : Q'∈D := ⟨q,hq,rfl⟩
  have hp' : f P'=p := f.apply_symm_apply p
  have hq' : f Q'=q := f.apply_symm_apply q
  have hPheight : P'.1=R-p.1 := by
    have e := congrArg Prod.fst hp'
    rw [hf] at e; change R-P'.1=p.1 at e; linarith
  have hQheight : Q'.1=R-p.1 := by
    have e := congrArg Prod.fst hq'
    rw [hf] at e; change R-Q'.1=q.1 at e; linarith
  have hPpos : 0<P'.1 := by rw [hPheight]; linarith
  have hQpos : 0<Q'.1 := by rw [hQheight]; linarith
  have hPbal : tangentRead (-k₀/d) P'+tangentRead (-k₀/d) Q'=2*t := by
    have e := hOld.2.2.1
    change tangentRead k₀ p+tangentRead k₀ q=2*(1/2:ℝ) at e
    rw [← hp',← hq',hread,hread] at e
    have hanchor : inverseAnchor p q k₀=1/2 :=
      (inverse_anchor_equiv p q hD0 k₀ (1/2)).mpr rfl
    have hy : y₀=1/2+k₀*R := by
      have hh := congrArg Prod.snd (far_ordinate_formula p q he R k₀)
      change inverseAnchor p q k₀+k₀*R=y₀ at hh
      rw [hanchor] at hh; exact hh.symm
    have hh : d*(tangentRead (-k₀/d) P'+tangentRead (-k₀/d) Q'-2*t)=0 := by
      nlinarith only [e,htD,hy]
    have e' := (mul_eq_zero.mp hh).resolve_left (ne_of_gt hd)
    linarith
  have hOld' : CenteredBalanced D t (-k₀/d) P' Q' := by
    refine ⟨hP',hQ',hPbal,?_⟩
    intro z hz
    have hh := hOld.2.2.2 (f z) (hmem z hz)
    change tangentRead k₀ q≤tangentRead k₀ (f z) ∧ tangentRead k₀ (f z)≤tangentRead k₀ p at hh
    rw [← hp',← hq',hread,hread,hread] at hh
    exact ⟨le_of_mul_le_mul_left (by linarith [hh.1]) hd,
      le_of_mul_le_mul_left (by linarith [hh.2]) hd⟩
  have hnew := centered_closed_pair D r s hr hs' hr₁ hs₁ hRs t ht ht'
  have hsame := centered_slope_unique D hDside t (edgeSlope r s t) (-k₀/d) r s P' Q' hr₁ hs₁ hnew hOld'
  rw [hsame] at hnew
  have hfr : f r=p := by
    apply hmax _ (hmem _ hr)
    change tangentRead k₀ (f r)=tangentRead k₀ p
    rw [← hp',hread,hread,le_antisymm ((hOld'.2.2.2 r hr).2) ((hnew.2.2.2 P' hP').2)]
  have hfs : f s=q := by
    apply hmin _ (hmem _ hs')
    change tangentRead k₀ (f s)=tangentRead k₀ q
    rw [← hq',hread,hread,le_antisymm ((hnew.2.2.2 Q' hQ').1) ((hOld'.2.2.2 s hs').1)]
  have hreq : r=P' := f.injective (hfr.trans hp'.symm)
  have hseq : s=Q' := f.injective (hfs.trans hq'.symm)
  have hsD : pairSupports D P' Q' := by simpa only [hreq,hseq] using hRs
  obtain ⟨R',hR',hcap',hc'⟩ := opposite_locus_straight D hDc hDv hDi hDside hDzero hA' hB'
    ⟨VD,hVD⟩ P' Q' hP' hQ' hPpos hQpos (hPheight.trans hQheight.symm) hsD
  have hRle : R≤R' := by
    have hDA : f.symm (0,0)∈D := ⟨(0,0),hA,rfl⟩
    have eq := congrArg Prod.fst (f.apply_symm_apply ((0,0):P))
    rw [hf] at eq
    change R-(f.symm ((0,0):P)).1=0 at eq
    linarith [hcap' _ hDA]
  have hR'le : R'≤R := by
    have hn : edgeSlope P' Q' 1≤edgeSlope P' Q' 0 := by
      unfold edgeSlope
      apply (div_le_div_iff_of_pos_right (show 0<spanHeight P' Q' from add_pos hPpos hQpos)).mpr
      unfold slopeNumerator; linarith
    have hfront := (hc' _ ⟨hn,le_rfl⟩).1
    have hm := frontier_subset_closure hfront
    rw [hDc.isClosed.closure_eq] at hm
    exact hDcap _ hm
  have hRR : R'=R := le_antisymm hR'le hRle
  refine ⟨R,hR,hcap,?_⟩
  intro y
  constructor
  · intro hy
    have hyS : (R,y)∈S := ⟨hy,rfl⟩
    let τ := (y-a)/d
    have hτ : 0≤τ := div_nonneg (sub_nonneg.mpr (ha.2 ⟨_,hyS,rfl⟩)) hd.le
    have hτ' : τ≤1 := (div_le_one hd).mpr (by unfold d; linarith [hb.2 ⟨_,hyS,rfl⟩])
    have hτD : d*τ=y-a := by unfold τ; rw [mul_comm]; exact div_mul_cancel₀ _ (ne_of_gt hd)
    let l := edgeSlope P' Q' τ
    have hl : l∈Icc (edgeSlope P' Q' 1) (edgeSlope P' Q' 0) := by
      unfold l edgeSlope
      constructor <;> apply (div_le_div_iff_of_pos_right (show 0<spanHeight P' Q' from add_pos hPpos hQpos)).mpr <;> unfold slopeNumerator <;> linarith
    have hanchor : inverseAnchor P' Q' l=τ :=
      (inverse_anchor_equiv P' Q' (add_pos hPpos hQpos) l τ).mpr rfl
    have hfront := (hc' l hl).1
    rw [hRR,hanchor] at hfront
    have hcon := frontier_subset_closure hfront
    rw [hDc.isClosed.closure_eq] at hcon
    have hfcon := hmem _ hcon
    rw [hf] at hfcon
    change (R-R,a+d*(τ+l*R))∈C at hfcon
    rw [sub_self] at hfcon
    let k := -d*l
    have hcent := centered_closed_pair D P' Q' hP' hQ' hPpos hQpos hsD τ hτ hτ'
    have hbalance := hcent.2.2.1
    change tangentRead l P'+tangentRead l Q'=2*τ at hbalance
    have hkl : -k/d=l := by unfold k; field_simp
    have hsum : tangentRead k p+tangentRead k q=2*(a-k*R+d*τ) := by
      rw [← hp',← hq',hread,hread,hkl]
      nlinarith only [congrArg (fun x : ℝ=>d*x) hbalance]
    have hinv : inverseAnchor p q k=a+d*(τ+l*R) := by
      change (p.2-k*p.1)+(q.2-k*q.1)=2*(a-k*R+d*τ) at hsum
      unfold inverseAnchor spanHeight k at *
      linarith
    have hkC : (0,inverseAnchor p q k)∈C := by rw [hinv]; exact hfcon
    have hk := (inverse_segment_membership C hv hzero hA hB p q hD0 k).mp hkC
    have hY : y=farOrdinate p q R k := by
      have h := congrArg Prod.snd (far_ordinate_formula p q he R k)
      change inverseAnchor p q k+k*R=farOrdinate p q R k at h
      rw [hinv] at h
      unfold k at h
      nlinarith only [h,hτD]
    exact (far_ordinate_interval p q R hR y).mp ⟨k,hk,hY⟩
  · intro hy
    obtain ⟨k,hk,rfl⟩ := (far_ordinate_interval p q R hR y).mpr hy
    exact hupper k hk

/-- The exact far maximal edge is a reflected homothetic image
of the original edge around the retained pair midpoint.
The length factor has not been assumed to be one. -/
theorem far_face_length_factor (p q : P) (hp : 0<p.1) (he : p.1=q.1) (R : ℝ) :
    farOrdinate p q R (edgeSlope p q 0)-farOrdinate p q R (edgeSlope p q 1)
      =(R-p.1)/p.1 := by
  unfold farOrdinate edgeSlope slopeNumerator spanHeight
  rw [← he]
  field_simp
  ring

/-- The inverse face transport reflects and scales the original
anchor about the actual pair midpoint. It gives the exact
endpoint correspondence, not just a length estimate. -/
theorem far_face_homothety (p q : P) (hp : 0<p.1) (he : p.1=q.1)
    (R t : ℝ) :
    (R,farOrdinate p q R (edgeSlope p q t))=
      pairMidpoint p q+((R-p.1)/p.1) • (pairMidpoint p q-((0,t):P)) := by
  apply Prod.ext
  · change R=p.1+(R-p.1)/p.1*(p.1-0)
    field_simp
    ring
  · change farOrdinate p q R (edgeSlope p q t)=
      (p.2+q.2)/2+(R-p.1)/p.1*((p.2+q.2)/2-t)
    unfold farOrdinate edgeSlope slopeNumerator spanHeight
    rw [← he]
    field_simp
    ring

/-- Exact equality of the two edge lengths is equivalent to the
retained support pair halfway between the two supporting lines. -/
theorem far_face_equal_length_iff (p q : P) (hp : 0<p.1) (he : p.1=q.1) (R : ℝ) :
    farOrdinate p q R (edgeSlope p q 0)-farOrdinate p q R (edgeSlope p q 1)=1 ↔ R=2*p.1 := by
  rw [far_face_length_factor p q hp he]
  constructor
  · intro h
    have e := (div_eq_iff (ne_of_gt hp)).mp h
    linarith
  · intro h
    rw [h]
    have e : 2*p.1-p.1=p.1 := by ring
    rw [e,div_self (ne_of_gt hp)]

/-- Under the same halfway condition, the far endpoints really are
the reflections of the original endpoints, not a scaled copy. -/
theorem far_face_reflection_if_halfway (p q : P) (hp : 0<p.1) (he : p.1=q.1)
    (R : ℝ) (hR : R=2*p.1) (t : ℝ) :
    (R,farOrdinate p q R (edgeSlope p q t))=(2:ℝ) • pairMidpoint p q-((0,t):P) := by
  rw [far_face_homothety p q hp he R t,hR]
  have e : (2*p.1-p.1)/p.1=1 := by
    rw [show 2*p.1-p.1=p.1 by ring,div_self (ne_of_gt hp)]
  rw [e,one_smul,two_smul]
  abel

#print axioms far_ordinate_formula
#print axioms far_ordinate_interval
#print axioms reverse_maximal_face
#print axioms far_face_length_factor
#print axioms far_face_homothety
#print axioms far_face_equal_length_iff
#print axioms far_face_reflection_if_halfway
end ReverseMaximalFace
