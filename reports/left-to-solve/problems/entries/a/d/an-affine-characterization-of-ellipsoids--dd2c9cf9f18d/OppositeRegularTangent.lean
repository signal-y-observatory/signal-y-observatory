import TangentPositiveWitness
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace OppositeRegularTangent
open ReflectedAreaConvexity SharedEdgeVertexPair SmoothBalancedSupport BalancedSupportFaces
open FlatAnchorRecovery QuadrilateralEdgeStrip SmoothMidlineReciprocity SmoothSupportNormal TangentPositiveWitness
abbrev P := ReflectedAreaConvexity.P

/-- Support stationarity for a regular boundary path, without
requiring the point itself to be a unique supporting site. -/
theorem support_derivative_zero (C : Set P) (r : P) (L : P→ₗ[ℝ]ℝ)
    (hmax : ∀ z∈C,L z≤L r) (γ : ℝ→P) (a : ℝ) (v : P)
    (ha : γ a=r) (hγ : HasDerivAt γ v a) (hmem : ∀ t,γ t∈C) : L v=0 := by
  have h := (continuousRead L).hasFDerivAt.comp_hasDerivAt a hγ
  have hd : HasDerivAt (fun t=>L (γ t)) (L v) a := by
    simpa only [Function.comp_def,continuousRead_apply] using h
  have hm : IsLocalMax (fun t=>L (γ t)) a :=
    Filter.Eventually.of_forall (fun t=>by change L (γ t)≤L (γ a); rw [ha]; exact hmax _ (hmem t))
  exact hm.hasDerivAt_eq_zero hd

/-- A unique actual balanced support pair at a regular boundary
anchor has its chord parallel to the actual tangent. This transports
the positive-witness gate in an invertible chart, without a strict
convexity hypothesis on the body. -/
theorem regular_balanced_contact_tangent (C : Set P) (hc : IsCompact C)
    (hv : Convex ℝ C) (hint : (interior C).Nonempty)
    (hconst : ∃ V : ℝ≥0∞,∀ z∈frontier C,volume (hullAt C z)=V)
    (r p q : P) (hp : p∈C) (hq : q∈C)
    (L N : P→ₗ[ℝ]ℝ) (hLn : ∃ d,L d≠0)
    (hL : ∀ z∈C,L z≤L r)
    (hsep : N q<N p) (hbal : N p+N q=2*N r)
    (hbounds : ∀ z∈C,N q≤N z ∧ N z≤N p)
    (hmax : ∀ z∈C,N z=N p→z=p)
    (hmin : ∀ z∈C,N z=N q→z=q)
    (γ : ℝ→P) (a : ℝ) (v : P) (hvn : v≠0)
    (ha : γ a=r) (hγ : HasDerivAt γ v a)
    (hfront : ∀ t,γ t∈frontier C) : L p=L q := by
  have hmem (t : ℝ) : γ t∈C := by
    have h := frontier_subset_closure (hfront t); rwa [hc.isClosed.closure_eq] at h
  have hLv := support_derivative_zero C r L hL γ a v ha hγ hmem
  have hNn : ∃ d,N d≠0 := by
    by_contra! hn
    rw [hn p,hn q] at hsep; exact (lt_irrefl _ hsep)
  have hNv : N v≠0 := by
    intro hn
    obtain ⟨c,hc',hpro⟩ := common_tangent_proportional L N v hvn hLn hNn hLv hn
    have hLp := hL p hp
    have hLq := hL q hq
    rw [hpro p,hpro r] at hLp
    rw [hpro q,hpro r] at hLq
    rcases lt_or_gt_of_ne hc' with hneg|hpos
    · have h := mul_pos_of_neg_of_neg hneg (show N q-N r<0 by linarith)
      nlinarith only [h,hLq]
    · have h := mul_pos hpos (show 0<N p-N r by linarith)
      nlinarith only [h,hLp]
  obtain ⟨d,hd⟩ := hLn
  obtain ⟨u,hLu⟩ : ∃ u,L u<0 := by
    rcases lt_or_gt_of_ne hd with h|h
    · exact ⟨d,h⟩
    · exact ⟨-d,by rw [map_neg]; linarith⟩
  let w := (N v)⁻¹ • v
  have hNw : N w=1 := by unfold w; rw [map_smul]; change (N v)⁻¹*N v=1; exact inv_mul_cancel₀ hNv
  have hLw : L w=0 := by unfold w; rw [map_smul,hLv,smul_zero]
  have hwn : w≠0 := by
    intro h; rw [h,map_zero] at hNw; norm_num at hNw
  have hdet : u.1*w.2-u.2*w.1≠0 := by
    intro he
    have hdet : det w u=0 := by unfold det; linarith only [he]
    obtain ⟨c,hc'⟩ := parallel_recover w u hwn hdet
    rw [hc',map_smul,hLw,smul_zero] at hLu
    exact (lt_irrefl _ hLu)
  let f := diagonalPlacement r u w hdet
  have hf (z : P) : f z=r+z.1 • u+z.2 • w := diagonalPlacement_formula r u w hdet z
  have hf0 : f 0=r := by rw [hf]; simp
  have hfV : f (0,1)=r+w := by rw [hf]; simp
  let D := f.symm '' C
  have hDc : IsCompact D := hc.image (affine_continuous f.symm)
  have hDv : Convex ℝ D := hv.affine_image f.symm.toAffineMap
  have hDi : (interior D).Nonempty := by
    have e : (affineHomeo f.symm) '' interior C=interior D := (affineHomeo f.symm).image_interior C
    rw [← e]; exact hint.image _
  have hDmem (z : P) (hz : z∈D) : f z∈C := by
    obtain ⟨s,hs,rfl⟩ := hz; simpa using hs
  have hD0 : (0:P)∈D := ⟨r,ha ▸ hmem a,by rw [← hf0,f.symm_apply_apply]⟩
  have hLread (z : P) : L (f z)=L r+z.1*L u := by
    rw [hf,map_add,map_add,map_smul,map_smul,hLw]; simp
  have hside (z : P) (hz : z∈D) : 0≤z.1 := by
    have hb := hL (f z) (hDmem z hz)
    rw [hLread] at hb
    by_contra! hh
    have hp := mul_pos_of_neg_of_neg hh hLu
    linarith
  let k := -N u
  have hNread (z : P) : N (f z)=N r+tangentRead k z := by
    rw [hf,map_add,map_add,map_smul,map_smul,hNw]
    change N r+z.1*N u+z.2*1=N r+(z.2-k*z.1)
    unfold k; ring
  let P' := f.symm p
  let Q' := f.symm q
  have hp' : f P'=p := f.apply_symm_apply p
  have hq' : f Q'=q := f.apply_symm_apply q
  have hP' : P'∈D := ⟨p,hp,rfl⟩
  have hQ' : Q'∈D := ⟨q,hq,rfl⟩
  have hsep' : tangentRead k Q'<tangentRead k P' := by
    rw [← hp',← hq',hNread,hNread] at hsep
    linarith
  have hbal' : tangentRead k P'+tangentRead k Q'=0 := by
    rw [← hp',← hq',hNread,hNread] at hbal
    linarith
  have hpair : BalancedPair D k P' Q' := by
    refine ⟨hP',hQ',hbal',?_⟩
    intro z hz
    have h := hbounds (f z) (hDmem z hz)
    rw [← hp',← hq',hNread,hNread,hNread] at h
    exact ⟨by linarith [h.1],by linarith [h.2]⟩
  have hmax' (z : P) (hz : z∈D) (he : tangentRead k z=tangentRead k P') : z=P' := by
    apply f.injective
    rw [hp']
    apply hmax _ (hDmem z hz)
    rw [← hp',hNread,hNread,he]
  have hmin' (z : P) (hz : z∈D) (he : tangentRead k z=tangentRead k Q') : z=Q' := by
    apply f.injective
    rw [hq']
    apply hmin _ (hDmem z hz)
    rw [← hq',hNread,hNread,he]
  have hDC : f '' D=C := by unfold D; rw [image_image]; simp
  have hFfront : (affineHomeo f) '' frontier D=frontier C := by
    rw [(affineHomeo f).image_frontier]; change frontier (f '' D)=_; rw [hDC]
  have hDfront : (affineHomeo f.symm) '' frontier C=frontier D := (affineHomeo f.symm).image_frontier C
  obtain ⟨V,hV⟩ := hconst
  have hDconst : ∃ V : ℝ≥0∞,∀ z∈frontier D,volume (hullAt D z)=V := by
    refine ⟨ENNReal.ofReal |LinearMap.det f.symm.linear.toLinearMap| * V,?_⟩
    intro z hz
    have hfz : f z∈frontier C := by rw [← hFfront]; exact ⟨z,hz,rfl⟩
    have e := affine_hullAt f.symm C (f z)
    rw [f.symm_apply_apply] at e
    change f.symm '' hullAt C (f z)=hullAt D z at e
    rw [← e,affine_volume,hV _ hfz]
  let η : ℝ→P := fun t=>f.symm (γ (a+(N v)⁻¹*t))
  have hη0 : η 0=0 := by
    change f.symm (γ (a+(N v)⁻¹*0))=0
    rw [mul_zero,add_zero,ha,← hf0,f.symm_apply_apply]
  have hshift : HasDerivAt (fun t : ℝ=>γ (a+(N v)⁻¹*t)) w 0 := by
    have h := hγ.scomp_of_eq (0:ℝ) (((hasDerivAt_id (0:ℝ)).const_mul (N v)⁻¹).const_add a) (by simp)
    simpa [Function.comp_def,w] using h
  let F := f.symm.linear.toLinearMap.toContinuousLinearMap
  have hF (z : P) : F z=f.symm.linear z := rfl
  have hderiv : HasDerivAt η (F w) 0 := by
    have h := (F.hasFDerivAt.comp_hasDerivAt 0 hshift).add_const (f.symm 0)
    simpa only [η,Function.comp_def,hF,← affine_formula] using h
  have hFw : F w=(0,1) := by
    have e := affine_formula f.symm (f (0,1))
    have e0 := affine_formula f.symm (f 0)
    rw [f.symm_apply_apply,hfV,map_add] at e
    rw [f.symm_apply_apply,hf0] at e0
    rw [hF]
    calc
      f.symm.linear w = (f.symm.linear r+f.symm.linear w+f.symm 0) -
          (f.symm.linear r+f.symm 0) := by abel
      _ = (0,1) := by rw [← e,← e0,sub_zero]
  rw [hFw] at hderiv
  have hηfront (t : ℝ) : η t∈frontier D := by
    rw [← hDfront]
    exact ⟨γ (a+(N v)⁻¹*t),hfront _,rfl⟩
  have he := unique_balanced_tangent_stationarity D hDc hDv hDi hside hD0 hDconst k P' Q'
    hpair hsep' hmax' hmin' η hη0 hderiv hηfront
  rw [← hp',← hq',hLread,hLread,he]

/-- Every regular boundary contact on an interior balanced midline
of the original flat-face pair has vertical tangent, i.e. parallel
to the original supporting segment. -/
theorem regular_opposite_contact_vertical (C : Set P) (hc : IsCompact C)
    (hv : Convex ℝ C) (hint : (interior C).Nonempty)
    (hconst : ∃ V : ℝ≥0∞,∀ z∈frontier C,volume (hullAt C z)=V)
    (p q : P) (hp : p∈C) (hq : q∈C) (hp₁ : 0<p.1) (hq₁ : 0<q.1)
    (he : p.1=q.1) (hs : pairSupports C p q)
    (t : ℝ) (ht : 0<t) (ht' : t<1) (R : ℝ)
    (r : P) (hr : r=CornerInverse.midlinePoint t (edgeSlope p q t) R)
    (L : P→ₗ[ℝ]ℝ) (hLn : ∃ d,L d≠0) (hL : ∀ z∈C,L z≤L r)
    (γ : ℝ→P) (a : ℝ) (v : P) (hvn : v≠0)
    (ha : γ a=r) (hγ : HasDerivAt γ v a) (hfront : ∀ s,γ s∈frontier C) : v.1=0 := by
  obtain ⟨h,hmax,hmin⟩ := shared_pair_centered C p q hp hq hp₁ hq₁ hs t ht ht'
  let N := tangentRead (edgeSlope p q t)
  have hrN : N r=t := by rw [hr]; change t+edgeSlope p q t*R-edgeSlope p q t*R=t; ring
  have hsep : N q<N p := by
    apply lt_of_le_of_ne ((h.2.2.2 q hq).2)
    intro e
    obtain ⟨z,hz⟩ := hint
    have hb := h.2.2.2 z (interior_subset hz)
    have heq : N z=N p := by change N q≤N z ∧ N z≤N p at hb; linarith
    apply SmoothMidlineCriterion.interior_not_max C N ⟨(0,1),by change 1-edgeSlope p q t*0≠0; norm_num⟩ z hz
    intro w hw
    rw [heq]; exact (h.2.2.2 w hw).2
  have hbal : N p+N q=2*N r := by rw [hrN]; exact h.2.2.1
  have hLpq := regular_balanced_contact_tangent C hc hv hint hconst r p q hp hq L N hLn hL
    hsep hbal h.2.2.2 hmax hmin γ a v hvn ha hγ hfront
  have hq₂ : q.2<p.2 := by
    change q.2-edgeSlope p q t*q.1<p.2-edgeSlope p q t*p.1 at hsep
    rw [← he] at hsep; linarith
  have hLp := linear_read L p
  have hLq := linear_read L q
  rw [← he] at hLq
  have hprod : (p.2-q.2)*L (0,1)=0 := by nlinarith only [hLp,hLq,hLpq]
  have hLvert := (mul_eq_zero.mp hprod).resolve_left (ne_of_gt (sub_pos.mpr hq₂))
  have hLhor : L (1,0)≠0 := by
    intro hh
    obtain ⟨d,hd⟩ := hLn
    apply hd; rw [linear_read,hh,hLvert]; ring
  have hmem (t : ℝ) : γ t∈C := by
    have h := frontier_subset_closure (hfront t); rwa [hc.isClosed.closure_eq] at h
  have hLv := support_derivative_zero C r L hL γ a v ha hγ hmem
  rw [linear_read,hLvert,mul_zero,add_zero] at hLv
  exact (mul_eq_zero.mp hLv).resolve_right hLhor

#print axioms support_derivative_zero
#print axioms regular_balanced_contact_tangent
#print axioms regular_opposite_contact_vertical
end OppositeRegularTangent
