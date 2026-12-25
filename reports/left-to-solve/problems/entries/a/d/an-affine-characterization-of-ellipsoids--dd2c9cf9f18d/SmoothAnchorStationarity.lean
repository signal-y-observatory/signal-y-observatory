import SmoothTangentArea
import QuadrilateralEdgeStrip
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Calculus.Deriv.Basic

open Set MeasureTheory Filter Asymptotics
open scoped ENNReal Topology
namespace SmoothAnchorStationarity
open ReflectedAreaConvexity SharedEdgeVertexPair QuadrilateralEdgeStrip SmoothTangentWitness SmoothTangentArea

noncomputable def anchorArea (C : Set P) (x : P) : ℝ := (volume (hullAt C x)).toReal

theorem horizontal_anchor_area (C : Set P) (t : ℝ) :
    anchorArea C (0,t)=(volume (reflectedHull C 0 t)).toReal := by
  simp [anchorArea,hullAt,reflectedHull,horizontalAnchor]

/-- The existing horizontal shadow proof transports to an arbitrary
line of original anchor positions. Hence the finite area function
is convex on the entire planar affine carrier. -/
theorem anchor_area_convex (C : Set P) (hc : IsCompact C) (hv : Convex ℝ C) (hn : C.Nonempty) :
    ConvexOn ℝ univ (anchorArea C) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb hab
  by_cases hxy : x=y
  · subst y
    rw [← add_smul,hab,one_smul]
    change anchorArea C x≤a*anchorArea C x+b*anchorArea C x
    rw [← add_mul,hab,one_mul]
  let v := y-x
  let u : P := (v.2,-v.1)
  have hvne : v≠0 := fun h=>hxy (sub_eq_zero.mp h).symm
  have hdet : u.1*v.2-u.2*v.1≠0 := by
    change v.2*v.2-(-v.1)*v.1≠0
    intro h
    have hv1 : v.1=0 := by nlinarith [sq_nonneg v.1,sq_nonneg v.2]
    have hv2 : v.2=0 := by nlinarith [sq_nonneg v.1,sq_nonneg v.2]
    exact hvne (Prod.ext hv1 hv2)
  let f := diagonalPlacement x u v hdet
  let D := f.symm '' C
  have hD : f '' D=C := by unfold D; rw [image_image]; simp
  have hd : IsCompact D := hc.image (affine_continuous f.symm)
  have hdv : Convex ℝ D := hv.affine_image f.symm.toAffineMap
  have hdn : D.Nonempty := hn.image _
  have hread (r : ℝ) : f (0,r)=x+r • v := by
    unfold f; rw [diagonalPlacement_formula]; simp
  have h0 : f (0,0)=x := by rw [hread,zero_smul,add_zero]
  have h1 : f (0,1)=y := by rw [hread,one_smul]; unfold v; abel
  have hmix : f (0,b)=a • x+b • y := by
    rw [hread]; unfold v
    rw [smul_sub]
    have he : (a+b) • x=x := by rw [hab,one_smul]
    rw [add_smul] at he
    calc
      x+(b • y-b • x) = (a • x+b • x)+(b • y-b • x) := congrArg (fun z : P=>z+(b • y-b • x)) he.symm
      _ = _ := by abel
  let k := (ENNReal.ofReal |LinearMap.det f.linear.toLinearMap|).toReal
  have hk : 0≤k := ENNReal.toReal_nonneg
  have harea (r : ℝ) : anchorArea C (f (0,r))=k*(volume (reflectedHull D 0 r)).toReal := by
    unfold anchorArea
    rw [← hD,← affine_hullAt,affine_volume,ENNReal.toReal_mul]
    change k*(volume (hullAt D (0,r))).toReal=_
    rw [← horizontal_anchor_area]; rfl
  have hc' := reflected_area_convex D 0 hd hdv hdn
  have hm := hc'.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (1:ℝ)) ha hb hab
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at hm
  rw [← hmix,← h0,← h1,harea,harea,harea]
  change k*(volume (reflectedHull D 0 b)).toReal≤
      a*(k*(volume (reflectedHull D 0 0)).toReal)+b*(k*(volume (reflectedHull D 0 1)).toReal)
  nlinarith [mul_le_mul_of_nonneg_left hm hk]

theorem anchor_area_locally_lipschitz (C : Set P) (hc : IsCompact C) (hv : Convex ℝ C) (hn : C.Nonempty) :
    LocallyLipschitz (anchorArea C) :=
  (anchor_area_convex C hc hv hn).locallyLipschitz

/-- A regular tangent path through the original anchor differs
from its tangent line by o(t). Finite convex area is locally
Lipschitz, so constant area along the path excludes any nonzero
linear gain along the tangent. -/
theorem tangent_stationarity (C : Set P) (hc : IsCompact C) (hv : Convex ℝ C)
    (p q : P) (hp : p∈C) (hq : q∈C) (hp₁ : 0<p.1) (hq₁ : 0<q.1)
    (hside : ∀ u∈C,0≤u.1) (hs : supportsZero C p q)
    (γ : ℝ→P) (hγ0 : γ 0=0) (hγ : HasDerivAt γ (0,1) 0)
    (hconst : ∀ᶠ t in 𝓝 (0:ℝ), anchorArea C (γ t)=anchorArea C 0) :
    p.1=q.1 := by
  let F := anchorArea C
  obtain ⟨K,A,hA,hLip⟩ := anchor_area_locally_lipschitz C hc hv ⟨p,hp⟩ (0:P)
  let e := (2*(p.1-q.1)/(p.1+q.1))*(2*min p.1 q.1)
  have heq : e=0 ↔ p.1=q.1 := by
    have hden : p.1+q.1≠0 := by linarith
    have hd : 0<2*min p.1 q.1 := by positivity
    unfold e
    constructor
    · intro h
      have hh := (mul_eq_zero.mp h).resolve_right (ne_of_gt hd)
      exact sub_eq_zero.mp (by
        have he := (div_eq_zero_iff.mp hh).resolve_right hden
        linarith)
    · intro h; rw [h,sub_self]; simp
  by_contra hne
  have hen : e≠0 := fun h=>hne (heq.mp h)
  let ε := |e|/(2*((K:ℝ)+1))
  have hK : 0≤(K:ℝ) := NNReal.coe_nonneg K
  have hε : 0<ε := div_pos (abs_pos.mpr hen) (by linarith)
  have hεK : (K:ℝ)*ε< |e| := by
    unfold ε
    have hden : 0<2*((K:ℝ)+1) := by linarith
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ hden).mpr
    nlinarith [abs_pos.mpr hen,mul_nonneg hK (abs_nonneg e)]
  have hline (t : ℝ) : t • ((0,1):P)=(0,t) := by apply Prod.ext <;> simp
  have herr : (fun t : ℝ=>γ t-(0,t)) =o[𝓝 (0:ℝ)] (fun t : ℝ=>t) := by
    have h := hγ.isLittleO
    simpa only [hγ0,sub_zero,hline] using h
  have hbnd : ∀ᶠ t in 𝓝 (0:ℝ), ‖γ t-(0,t)‖≤ε*‖t‖ := herr.bound hε
  have hγA : ∀ᶠ t in 𝓝 (0:ℝ), γ t∈A := by
    have ht : Tendsto γ (𝓝 (0:ℝ)) (𝓝 (γ 0)) := hγ.continuousAt
    rw [hγ0] at ht
    exact ht hA
  have htA : ∀ᶠ t : ℝ in 𝓝 (0:ℝ), ((0,t):P)∈A := by
    have ht : ContinuousAt (fun t : ℝ => ((0,t):P)) 0 := by fun_prop
    exact ht hA
  have hlocal : ∀ᶠ t : ℝ in 𝓝 (0:ℝ), F (0,t)-F 0≤(K:ℝ)*ε*|t| := by
    filter_upwards [hγA,htA,hbnd,hconst] with t hγt ht hδ hct
    have hL := hLip.dist_le_mul _ ht _ hγt
    change dist (F (0,t)) (F (γ t))≤(K:ℝ)*dist ((0,t):P) (γ t) at hL
    rw [dist_comm ((0,t):P),dist_eq_norm (γ t) ((0,t):P),Real.dist_eq,show F (γ t)=F 0 from hct] at hL
    have hδ' : ‖γ t-(0,t)‖≤ε*|t| := by simpa [Real.norm_eq_abs] using hδ
    have heL := hL.trans (mul_le_mul_of_nonneg_left hδ' hK)
    linarith [le_abs_self (F (0,t)-F 0),heL]
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff.mp hlocal
  have harea (t : ℝ) (hsgn : (0≤t ∧ q.1≤p.1) ∨ (t≤0 ∧ p.1≤q.1)) :
      F 0+t*e≤F (0,t) := by
    have h := real_area_linear_gain C hc hv p q hp hq hp₁ hq₁ hside hs t hsgn
    change anchorArea C 0+t*e≤anchorArea C (0,t)
    rw [show (0:P)=(0,0) by rfl,horizontal_anchor_area,horizontal_anchor_area]
    unfold e; nlinarith
  rcases lt_or_gt_of_ne hen with hn|hp'
  · let t := -r/2
    have ht : t<0 := by unfold t; linarith
    have htball : dist t 0<r := by rw [Real.dist_eq,sub_zero,abs_of_neg ht]; unfold t; linarith
    have hle : p.1≤q.1 := by
      by_contra! hh
      have hpos : 0<e := by unfold e; positivity
      linarith
    have hlo := harea t (Or.inr ⟨ht.le,hle⟩)
    have hup := hball htball
    rw [abs_of_neg ht] at hup
    rw [abs_of_neg hn] at hεK
    nlinarith [mul_pos_of_neg_of_neg ht (show e+(K:ℝ)*ε<0 by linarith)]
  · let t := r/2
    have ht : 0<t := by unfold t; linarith
    have htball : dist t 0<r := by rw [Real.dist_eq,sub_zero,abs_of_pos ht]; unfold t; linarith
    have hle : q.1≤p.1 := by
      by_contra! hh
      have hneg : e<0 := by
        unfold e
        exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by linarith) (by linarith)) (by positivity)
      linarith
    have hlo := harea t (Or.inl ⟨ht.le,hle⟩)
    have hup := hball htball
    rw [abs_of_pos ht] at hup
    rw [abs_of_pos hp'] at hεK
    nlinarith [mul_pos ht (show 0<e-(K:ℝ)*ε by linarith)]

#print axioms horizontal_anchor_area
#print axioms anchor_area_convex
#print axioms anchor_area_locally_lipschitz
#print axioms tangent_stationarity
end SmoothAnchorStationarity
