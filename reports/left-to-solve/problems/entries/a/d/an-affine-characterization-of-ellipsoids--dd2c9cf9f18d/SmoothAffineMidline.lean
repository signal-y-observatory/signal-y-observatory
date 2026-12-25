import SmoothBalancedSupport
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace SmoothAffineMidline
open QuadrilateralEdgeStrip SmoothAnchorStationarity SmoothBalancedSupport
open SmoothMidlineReciprocity SmoothSupportNormal SmoothMidlineCriterion
abbrev P := ReflectedAreaConvexity.P

/-- A regular boundary curve through each original support point. -/
def RegularSupportBoundary (C : Set P) : Prop :=
  ∀ (p q : P) (L : P →ₗ[ℝ] ℝ), Opposite C L p q →
    ∃ γ : ℝ→P, ∃ t : ℝ, ∃ u : P, u≠0 ∧ γ t=p ∧
      (∀ z,γ z∈frontier C) ∧ HasDerivAt γ u t

theorem anchorArea_image (f : P ≃ᵃ[ℝ] P) (C : Set P) (z : P) :
    anchorArea (f '' C) (f z)=|LinearMap.det f.linear.toLinearMap| * anchorArea C z := by
  unfold anchorArea
  rw [← affine_hullAt,affine_volume,ENNReal.toReal_mul,ENNReal.toReal_ofReal (abs_nonneg _)]

/-- A chart changes the read by a common offset, preserving all
support bounds and recovering the same original contact sites. -/
theorem opposite_chart (f : P ≃ᵃ[ℝ] P) (C : Set P)
    (N : P →ₗ[ℝ] ℝ) (p q : P) (hpq : Opposite (f.symm '' C) N p q) :
    Opposite C (N.comp f.symm.linear.toLinearMap) (f p) (f q) := by
  let M := N.comp f.symm.linear.toLinearMap
  have hread (z : P) : M (f z)=N z-N (f.symm 0) := by
    have e := congrArg N (affine_formula f.symm (f z))
    rw [f.symm_apply_apply,map_add] at e
    change N z=M (f z)+N (f.symm 0) at e
    linarith
  have hmem (z : P) (hz : z∈f.symm '' C) : f z∈C := by
    obtain ⟨w,hw,rfl⟩ := hz
    simpa using hw
  refine ⟨hmem p hpq.1,hmem q hpq.2.1,?_,?_⟩
  · change M (f q)<M (f p)
    rw [hread,hread]; linarith [hpq.2.2.1]
  · intro z hz
    let w := f.symm z
    have hw : w∈f.symm '' C := ⟨z,hz,rfl⟩
    have e : f w=z := f.apply_symm_apply z
    have hr := hpq.2.2.2 w hw
    change (M (f q)≤M z ∧ M z≤M (f p)) ∧
      (M z=M (f p)→z=f p) ∧ (M z=M (f q)→z=f q)
    rw [← e,hread,hread,hread]
    exact ⟨⟨by linarith [hr.1.1],by linarith [hr.1.2]⟩,
      fun h=>congrArg f (hr.2.1 (by linarith)),
      fun h=>congrArg f (hr.2.2 (by linarith))⟩

/-- The normalized first-variation gate is a gate at the original
support point, not a property of a replacement body. -/
theorem original_tangent_gate (C : Set P) (hc : IsCompact C)
    (hstrict : StrictConvex ℝ C) (hint : (interior C).Nonempty)
    (hboundary : RegularSupportBoundary C)
    (hconst : ∃ r : ℝ, ∀ z∈frontier C,anchorArea C z=r) :
    TangentialGate C := by
  intro x x' L hx
  obtain ⟨γ,a,v,hv,ha,hfront,hγ⟩ := hboundary x x' L hx
  obtain ⟨r,hr⟩ := hconst
  have hmem (z : ℝ) : γ z∈C := by
    have h := frontier_subset_closure (hfront z)
    rwa [hc.isClosed.closure_eq] at h
  have hxγ : Opposite C L (γ a) x' := ha.symm ▸ hx
  have hLv := support_tangent_zero C γ v a hγ hmem x' L hxγ
  let u := x'-x
  have hLu : L u<0 := by
    unfold u; rw [map_sub]; linarith [hx.2.2.1]
  have hd : u.1*v.2-u.2*v.1≠0 := by
    intro he
    have hdet : det v u=0 := by unfold det; linarith only [he]
    obtain ⟨c,hc'⟩ := parallel_recover v u hv hdet
    rw [hc',map_smul,hLv,smul_zero] at hLu
    exact (lt_irrefl _ hLu)
  let f := diagonalPlacement x u v hd
  have hf (z : P) : f z=x+z.1 • u+z.2 • v := diagonalPlacement_formula x u v hd z
  have hf0 : f 0=x := by rw [hf]; simp
  have hf1 : f (1,0)=x' := by rw [hf]; simp [u]
  have hfV : f (0,1)=x+v := by rw [hf]; simp
  let D := f.symm '' C
  have hDc : IsCompact D := hc.image (affine_continuous f.symm)
  have hDs : StrictConvex ℝ D := hstrict.affine_image (f := f.symm.toAffineMap) (affineHomeo f.symm).isOpenMap
  have hDi : (interior D).Nonempty := by
    have e : (affineHomeo f.symm) '' interior C=interior D := (affineHomeo f.symm).image_interior C
    rw [← e]; exact hint.image _
  have hDmem (z : P) (hz : z∈D) : f z∈C := by
    obtain ⟨w,hw,rfl⟩ := hz
    simpa using hw
  have hread (z : P) : L (f z)=L x+z.1*L u := by
    rw [hf,map_add,map_add,map_smul,map_smul,hLv]; simp
  have hside (z : P) (hz : z∈D) : 0≤z.1 := by
    have hb := (hx.2.2.2 (f z) (hDmem z hz)).1.2
    rw [hread] at hb
    by_contra! h
    have hp := mul_pos_of_neg_of_neg h hLu
    linarith
  have hcontact (z : P) (hz : z∈D) (he : z.1=0) : z=0 := by
    have eq : L (f z)=L x := by rw [hread,he]; ring
    have eq' := (hx.2.2.2 (f z) (hDmem z hz)).2.1 eq
    exact f.injective (eq'.trans hf0.symm)
  have hdD : (1,0)∈D := ⟨x',hx.2.1,by rw [← hf1,f.symm_apply_apply]⟩
  let η : ℝ→P := fun t => f.symm (γ (a+t))
  have hη0 : η 0=0 := by change f.symm (γ (a+0))=0; rw [add_zero,ha,← hf0,f.symm_apply_apply]
  have hshift : HasDerivAt (fun t : ℝ=>γ (a+t)) v 0 := by
    have h := hγ.scomp_of_eq (0:ℝ) ((hasDerivAt_id (0:ℝ)).const_add a) (by simp)
    simpa [Function.comp_def] using h
  let F := f.symm.linear.toLinearMap.toContinuousLinearMap
  have hF (z : P) : F z=f.symm.linear z := rfl
  have hderiv : HasDerivAt η (F v) 0 := by
    have h := (F.hasFDerivAt.comp_hasDerivAt 0 hshift).add_const (f.symm 0)
    simpa only [η,Function.comp_def,hF,← affine_formula] using h
  have hFv : F v=(0,1) := by
    have e := affine_formula f.symm (f (0,1))
    have e0 := affine_formula f.symm (f 0)
    rw [f.symm_apply_apply,hfV,map_add] at e
    rw [f.symm_apply_apply,hf0] at e0
    rw [hF]
    calc
      f.symm.linear v = (f.symm.linear x+f.symm.linear v+f.symm 0) -
          (f.symm.linear x+f.symm 0) := by abel
      _ = (0,1) := by rw [← e,← e0,sub_zero]
  rw [hFv] at hderiv
  have hηconst : ∀ᶠ t in 𝓝 (0:ℝ), anchorArea D (η t)=anchorArea D 0 := by
    apply Eventually.of_forall
    intro t
    have e := anchorArea_image f.symm C (γ (a+t))
    have e0 := anchorArea_image f.symm C (γ a)
    rw [hr _ (hfront _)] at e e0
    change anchorArea D (η t)=_ at e
    have h0 : f.symm (γ a)=0 := by rw [ha,← hf0,f.symm_apply_apply]
    rw [h0] at e0
    exact e.trans e0.symm
  obtain ⟨p,q,k,hpq,hbal,he⟩ := normalized_smooth_tangent_gate D hDc hDs hDi hside hcontact
    (1,0) hdD (by norm_num) η hη0 hderiv hηconst
  let N := tangentRead k
  let M := N.comp f.symm.linear.toLinearMap
  have hM (z : P) : M (f z)=N z-N (f.symm 0) := by
    have e := congrArg N (affine_formula f.symm (f z))
    rw [f.symm_apply_apply,map_add] at e
    change N z=M (f z)+N (f.symm 0) at e
    linarith
  refine ⟨f p,f q,M,opposite_chart f C N p q hpq,?_,?_⟩
  · rw [← hf0,hM p,hM q,hM 0,map_zero N]
    change N p+N q=0 at hbal
    linarith
  · rw [hread,hread,he]

/-- Actual constant reflected-hull area gives the halfway diameter
condition in every original direction, with exact recovered sites. -/
theorem smooth_area_midline_criterion (C : Set P) (hc : IsCompact C)
    (hstrict : StrictConvex ℝ C) (hint : (interior C).Nonempty)
    (hboundary : RegularSupportBoundary C)
    (hconst : ∃ r : ℝ, ∀ z∈frontier C,anchorArea C z=r)
    (L : P →ₗ[ℝ] ℝ) (hLn : ∃ d,L d≠0) :
    ∃ x x' p q : P, ∃ M : P →ₗ[ℝ] ℝ, Opposite C L x x' ∧ Opposite C M p q ∧
      L p=L q ∧ L p+L q=L x+L x' ∧ x+x'=p+q := by
  have hcurve (p q : P) (L : P →ₗ[ℝ] ℝ) (h : Opposite C L p q) :
      ∃ γ : ℝ→P, ∃ t : ℝ, ∃ u : P, u≠0 ∧ γ t=p ∧
        (∀ z,γ z∈C) ∧ HasDerivAt γ u t := by
    obtain ⟨γ,t,u,hu,he,hf,hd⟩ := hboundary p q L h
    refine ⟨γ,t,u,hu,he,?_,hd⟩
    intro z
    have e := frontier_subset_closure (hf z)
    rwa [hc.isClosed.closure_eq] at e
  exact regular_strict_midline_criterion C hc hstrict hint hcurve
    (original_tangent_gate C hc hstrict hint hboundary hconst) L hLn

#print axioms anchorArea_image
#print axioms opposite_chart
#print axioms original_tangent_gate
#print axioms smooth_area_midline_criterion
end SmoothAffineMidline
