import SmoothAffineMidline
open Set Filter MeasureTheory Asymptotics
open scoped Topology ENNReal
namespace OneSidedSupport
open ReflectedAreaConvexity SmoothTangentWitness SmoothTangentArea SmoothAnchorStationarity
open SmoothBalancedSupport SmoothMidlineCriterion SharedEdgeVertexPair

/-- A one-sided boundary path only prohibits gain into that side.
At a corner the two tangent directions must be retained separately. -/
theorem one_sided_stationarity (C : Set P) (hc : IsCompact C) (hv : Convex ℝ C)
    (p q : P) (hp : p∈C) (hq : q∈C) (hp₁ : 0<p.1) (hq₁ : 0<q.1)
    (hside : ∀ z∈C,0≤z.1) (hs : supportsZero C p q)
    (s : ℝ) (hsign : s=1 ∨ s= -1) (γ : ℝ→P) (hg : γ 0=0)
    (hd : HasDerivWithinAt γ (0,s) (Ici 0) 0)
    (hconst : ∀ᶠ t in 𝓝[Ici (0:ℝ)] 0, anchorArea C (γ t)=anchorArea C 0) :
    s*(p.1-q.1)≤0 := by
  let F := anchorArea C
  obtain ⟨K,A,hA,hLip⟩ := anchor_area_locally_lipschitz C hc hv ⟨p,hp⟩ 0
  let e := (2*(p.1-q.1)/(p.1+q.1))*(2*min p.1 q.1)
  by_contra! hh
  have hpos : 0<s*e := by
    have he : s*e=(2*(s*(p.1-q.1))/(p.1+q.1))*(2*min p.1 q.1) := by unfold e; ring
    rw [he]; positivity
  let ε := (s*e)/(2*((K:ℝ)+1))
  have hK : 0≤(K:ℝ) := NNReal.coe_nonneg K
  have hε : 0<ε := div_pos hpos (by linarith)
  have hεK : (K:ℝ)*ε<s*e := by
    unfold ε
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ (show 0<2*((K:ℝ)+1) by linarith)).mpr
    nlinarith [mul_nonneg hK hpos.le]
  have hline (t : ℝ) : t • ((0,s):P)=(0,s*t) := by
    apply Prod.ext <;> simp [mul_comm]
  have herr : (fun t : ℝ=>γ t-(0,s*t)) =o[𝓝[Ici (0:ℝ)] 0] (fun t : ℝ=>t) := by
    simpa only [hg,sub_zero,hline] using hd.isLittleO
  have hbnd := herr.bound hε
  have hγA : ∀ᶠ t in 𝓝[Ici (0:ℝ)] 0, γ t∈A := by
    have ht : Tendsto γ (𝓝[Ici (0:ℝ)] 0) (𝓝 (γ 0)) := hd.continuousWithinAt
    rw [hg] at ht; exact ht hA
  have htA : ∀ᶠ t : ℝ in 𝓝[Ici (0:ℝ)] 0, ((0,s*t):P)∈A := by
    have ht : ContinuousAt (fun t : ℝ=>((0,s*t):P)) 0 := by fun_prop
    have hz : (fun t : ℝ=>((0,s*t):P)) 0=0 := by simp
    have h : (fun t : ℝ=>((0,s*t):P)) ⁻¹' A∈𝓝 (0:ℝ) := ht (hz.symm ▸ hA)
    exact nhdsWithin_le_nhds h
  have hlocal : ∀ᶠ t : ℝ in 𝓝[Ici (0:ℝ)] 0, F (0,s*t)-F 0≤(K:ℝ)*ε*|t| := by
    filter_upwards [hγA,htA,hbnd,hconst] with t hγt ht hδ hct
    have hL := hLip.dist_le_mul _ ht _ hγt
    change dist (F (0,s*t)) (F (γ t))≤(K:ℝ)*dist ((0,s*t):P) (γ t) at hL
    rw [dist_comm ((0,s*t):P),dist_eq_norm (γ t) ((0,s*t):P),Real.dist_eq,
      show F (γ t)=F 0 from hct] at hL
    have hδ' : ‖γ t-(0,s*t)‖≤ε*|t| := by simpa [Real.norm_eq_abs] using hδ
    have heL := hL.trans (mul_le_mul_of_nonneg_left hδ' hK)
    linarith [le_abs_self (F (0,s*t)-F 0),heL]
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hlocal)
  let t : ℝ := r/2
  have ht : 0<t := by unfold t; linarith
  have htball : dist t 0<r := by rw [Real.dist_eq,sub_zero,abs_of_pos ht]; unfold t; linarith
  have hup := hball htball (show t∈Ici (0:ℝ) from ht.le)
  rw [abs_of_pos ht] at hup
  have hsgn : (0≤s*t ∧ q.1≤p.1) ∨ (s*t≤0 ∧ p.1≤q.1) := by
    rcases hsign with h|h
    · rw [h,one_mul] at hh ⊢
      exact Or.inl ⟨ht.le,by linarith⟩
    · rw [h,neg_one_mul] at hh ⊢
      exact Or.inr ⟨by linarith,by linarith⟩
  have hlo : F 0+(s*t)*e≤F (0,s*t) := by
    have h := real_area_linear_gain C hc hv p q hp hq hp₁ hq₁ hside hs (s*t) hsgn
    change anchorArea C 0+(s*t)*e≤anchorArea C (0,s*t)
    rw [show (0:P)=(0,0) by rfl,horizontal_anchor_area,horizontal_anchor_area]
    unfold e; nlinarith
  have hbad := mul_pos ht (sub_pos.mpr hεK)
  nlinarith only [hlo,hup,hbad]

/-- Oppositely directed one-sided paths along a single supporting
line force equality; neither path needs a two-sided derivative. -/
theorem paired_one_sided_stationarity (C : Set P) (hc : IsCompact C) (hv : Convex ℝ C)
    (p q : P) (hp : p∈C) (hq : q∈C) (hp₁ : 0<p.1) (hq₁ : 0<q.1)
    (hside : ∀ z∈C,0≤z.1) (hs : supportsZero C p q)
    (γ δ : ℝ→P) (hg : γ 0=0) (hδ : δ 0=0)
    (hd : HasDerivWithinAt γ (0,1) (Ici 0) 0)
    (hd' : HasDerivWithinAt δ (0,-1) (Ici 0) 0)
    (hconst : ∀ᶠ t in 𝓝[Ici (0:ℝ)] 0, anchorArea C (γ t)=anchorArea C 0)
    (hconst' : ∀ᶠ t in 𝓝[Ici (0:ℝ)] 0, anchorArea C (δ t)=anchorArea C 0) :
    p.1=q.1 := by
  have h₁ := one_sided_stationarity C hc hv p q hp hq hp₁ hq₁ hside hs 1 (Or.inl rfl) γ hg hd hconst
  have h₂ := one_sided_stationarity C hc hv p q hp hq hp₁ hq₁ hside hs (-1) (Or.inr rfl) δ hδ hd' hconst'
  linarith

#print axioms one_sided_stationarity
#print axioms paired_one_sided_stationarity
end OneSidedSupport
