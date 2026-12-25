import SmoothAnchorStationarity
import SmoothMidlineCriterion
import Mathlib.Topology.Order.IntermediateValue

open Set MeasureTheory
open scoped ENNReal
namespace SmoothBalancedSupport
open ReflectedAreaConvexity SharedEdgeVertexPair SmoothTangentWitness SmoothAnchorStationarity
open SmoothMidlineReciprocity SmoothMidlineCriterion

/-- Direction in a tangent chart; the longitudinal coefficient is
one, so the supporting reading is never the zero functional. -/
def tangentRead (k : ℝ) : ReflectedAreaConvexity.P →ₗ[ℝ] ℝ where
  toFun z := z.2-k*z.1
  map_add' a b := by simp; ring
  map_smul' a b := by simp [smul_eq_mul]; ring

noncomputable def upperRead (C : Set ReflectedAreaConvexity.P) (k : ℝ) : ℝ :=
  sSup (tangentRead k '' C)
noncomputable def lowerRead (C : Set ReflectedAreaConvexity.P) (k : ℝ) : ℝ :=
  sInf (tangentRead k '' C)

/-- Max/min readings exist at actual sites by compactness. -/
theorem tangent_extrema (C : Set ReflectedAreaConvexity.P) (hc : IsCompact C) (hn : C.Nonempty) (k : ℝ) :
    ∃ p∈C, ∃ q∈C, tangentRead k p=upperRead C k ∧ tangentRead k q=lowerRead C k ∧
      ∀ z∈C, lowerRead C k≤tangentRead k z ∧ tangentRead k z≤upperRead C k := by
  have hcon : Continuous (tangentRead k) := by change Continuous (fun z : ReflectedAreaConvexity.P=>z.2-k*z.1); fun_prop
  have hI := hc.image hcon
  have hne := hn.image (tangentRead k)
  have hmax := hI.isGreatest_sSup hne
  have hmin := hI.isLeast_sInf hne
  obtain ⟨p,hp,hp'⟩ := hmax.1
  obtain ⟨q,hq,hq'⟩ := hmin.1
  exact ⟨p,hp,q,hq,hp',hq',fun z hz=>⟨hmin.2 ⟨z,hz,rfl⟩,hmax.2 ⟨z,hz,rfl⟩⟩⟩

/-- Uniform height bounds make both support-value functions
Lipschitz in the direction parameter. This does not require the
maximizing site to stay unchanged. -/
theorem support_read_continuous (C : Set ReflectedAreaConvexity.P) (hc : IsCompact C) (hn : C.Nonempty)
    (H : ℝ) (hH : 0≤H) (hb : ∀ z∈C,0≤z.1 ∧ z.1≤H) :
    Continuous (upperRead C) ∧ Continuous (lowerRead C) := by
  let K : NNReal := ⟨H,hH⟩
  have hdiff (k l : ℝ) (z : ReflectedAreaConvexity.P) (hz : z∈C) :
      |tangentRead k z-tangentRead l z|≤H*|k-l| := by
    have he : tangentRead k z-tangentRead l z=(l-k)*z.1 := by simp [tangentRead]; ring
    rw [he,abs_mul,abs_of_nonneg (hb z hz).1,abs_sub_comm l k,mul_comm |k-l| z.1]
    exact mul_le_mul_of_nonneg_right (hb z hz).2 (abs_nonneg _)
  have hbounds (k l : ℝ) : |upperRead C k-upperRead C l|≤H*|k-l| ∧
      |lowerRead C k-lowerRead C l|≤H*|k-l| := by
    obtain ⟨p,hp,q,hq,heP,heQ,hk⟩ := tangent_extrema C hc hn k
    obtain ⟨r,hr,s,hs,heR,heS,hl⟩ := tangent_extrema C hc hn l
    have hdP := abs_le.mp (hdiff k l p hp)
    have hdQ := abs_le.mp (hdiff k l q hq)
    have hdR := abs_le.mp (hdiff k l r hr)
    have hdS := abs_le.mp (hdiff k l s hs)
    exact ⟨abs_le.mpr ⟨by linarith [(hk r hr).2,hdR.1],by linarith [(hl p hp).2,hdP.2]⟩,
      abs_le.mpr ⟨by linarith [(hl q hq).1,hdQ.1],by linarith [(hk s hs).1,hdS.2]⟩⟩
  have hlipU : LipschitzWith K (upperRead C) := by
    apply LipschitzWith.of_dist_le_mul
    intro k l
    change dist (upperRead C k) (upperRead C l)≤H*dist k l
    simpa only [Real.dist_eq] using (hbounds k l).1
  have hlipL : LipschitzWith K (lowerRead C) := by
    apply LipschitzWith.of_dist_le_mul
    intro k l
    change dist (lowerRead C k) (lowerRead C l)≤H*dist k l
    simpa only [Real.dist_eq] using (hbounds k l).2
  exact ⟨hlipU.continuous,hlipL.continuous⟩

/-- The balanced normal at one original tangent anchor exists by
a continuous sign change. No boundary-flat or second anchor is
required. At strict convexity its supporting sites are unique. -/
theorem balanced_tangent_pair (C : Set ReflectedAreaConvexity.P) (hc : IsCompact C)
    (hstrict : StrictConvex ℝ C) (hint : (interior C).Nonempty)
    (hside : ∀ z∈C,0≤z.1) (hcontact : ∀ z∈C,z.1=0→z=0)
    (d : ReflectedAreaConvexity.P) (hd : d∈C) (hd₁ : 0<d.1) :
    ∃ p q : ReflectedAreaConvexity.P, ∃ k : ℝ, Opposite C (tangentRead k) p q ∧
      0<p.1 ∧ 0<q.1 ∧ tangentRead k p+tangentRead k q=0 ∧ supportsZero C p q := by
  have hn : C.Nonempty := hint.mono interior_subset
  obtain ⟨H,hH⟩ := (hc.image continuous_fst).exists_isGreatest (hn.image Prod.fst)
  have hH₁ : 0≤H := (hside d hd).trans (hH.2 ⟨d,hd,rfl⟩)
  have hheight (z : ReflectedAreaConvexity.P) (hz : z∈C) : 0≤z.1 ∧ z.1≤H := ⟨hside z hz,hH.2 ⟨z,hz,rfl⟩⟩
  obtain ⟨B,hB⟩ := (hc.image (continuous_abs.comp continuous_snd)).exists_isGreatest (hn.image (abs ∘ Prod.snd))
  have hB₀ : 0≤B := (abs_nonneg d.2).trans (hB.2 ⟨d,hd,rfl⟩)
  have hlong (z : ReflectedAreaConvexity.P) (hz : z∈C) : -B≤z.2 ∧ z.2≤B := abs_le.mp (hB.2 ⟨z,hz,rfl⟩)
  let R := (2*B+1)/d.1
  have hR : 0<R := div_pos (by linarith) hd₁
  have hRd : R*d.1=2*B+1 := by unfold R; field_simp
  have hpos : 0≤upperRead C (-R)+lowerRead C (-R) := by
    obtain ⟨p,hp,q,hq,hP,hQ,hbounds⟩ := tangent_extrema C hc hn (-R)
    have h₁ := (hbounds d hd).2
    have h₂ := hlong q hq
    have h₃ := mul_nonneg hR.le (hside q hq)
    change d.2-(-R)*d.1≤_ at h₁
    change q.2-(-R)*q.1=_ at hQ
    nlinarith [(hlong d hd).1,hRd,h₁,h₂.1,h₃]
  have hneg : upperRead C R+lowerRead C R≤0 := by
    obtain ⟨p,hp,q,hq,hP,hQ,hbounds⟩ := tangent_extrema C hc hn R
    have h₁ := (hbounds d hd).1
    have h₂ := hlong p hp
    have h₃ := mul_nonneg hR.le (hside p hp)
    change _≤d.2-R*d.1 at h₁
    change p.2-R*p.1=_ at hP
    nlinarith [(hlong d hd).2,hRd,h₁,h₂.2,h₃]
  have hcont := (support_read_continuous C hc hn H hH₁ hheight).1.add
    (support_read_continuous C hc hn H hH₁ hheight).2
  have hI := intermediate_value_Icc' (show -R≤R by linarith) hcont.continuousOn
  obtain ⟨k,_,hk⟩ := hI (show (0:ℝ)∈Icc (upperRead C R+lowerRead C R) (upperRead C (-R)+lowerRead C (-R)) from ⟨hneg,hpos⟩)
  obtain ⟨p,q,hpair⟩ := strict_opposite_exists C hc hstrict hint (tangentRead k) ⟨(0,1),by change 1-k*0≠0; norm_num⟩
  obtain ⟨r,hr,s,hs,hR',hS',hbounds⟩ := tangent_extrema C hc hn k
  have hP : tangentRead k p=upperRead C k := le_antisymm ((hbounds p hpair.1).2) (by rw [← hR']; exact (hpair.2.2.2 r hr).1.2)
  have hQ : tangentRead k q=lowerRead C k := le_antisymm (by rw [← hS']; exact (hpair.2.2.2 s hs).1.1) ((hbounds q hpair.2.1).1)
  have hsum : tangentRead k p+tangentRead k q=0 := by rw [hP,hQ]; exact hk
  have hp₁ : 0<p.1 := by
    apply lt_of_le_of_ne (hside p hpair.1)
    intro he
    have h0 := hcontact p hpair.1 he.symm
    have hlt := hpair.2.2.1
    rw [h0,map_zero] at hsum hlt; linarith
  have hq₁ : 0<q.1 := by
    apply lt_of_le_of_ne (hside q hpair.2.1)
    intro he
    have h0 := hcontact q hpair.2.1 he.symm
    have hlt := hpair.2.2.1
    rw [h0,map_zero] at hsum hlt; linarith
  refine ⟨p,q,k,hpair,hp₁,hq₁,hsum,?_⟩
  have hD : 0<spanHeight p q := add_pos hp₁ hq₁
  have hN : slopeNumerator 0 p q=spanHeight p q*k := by
    change (p.2-k*p.1)+(q.2-k*q.1)=0 at hsum
    unfold slopeNumerator spanHeight; nlinarith
  have hread (z : ReflectedAreaConvexity.P) : supportRead 0 p q z=spanHeight p q*tangentRead k z := by
    unfold supportRead; rw [hN]; change _=spanHeight p q*(z.2-k*z.1); ring
  have hvals := source_support_values p q 0
  intro z hz
  have h := (hpair.2.2.2 z hz).1
  have hl := mul_le_mul_of_nonneg_left h.1 hD.le
  have hu := mul_le_mul_of_nonneg_left h.2 hD.le
  rw [← hread,← hread,hvals.2] at hl
  rw [← hread,← hread,hvals.1] at hu
  exact ⟨by linarith,hu⟩

/-- The normalized smooth body now has an actual balanced supporting
pair whose chord is parallel to the tangent, with no extra
support-pair existence assumption. -/
theorem normalized_smooth_tangent_gate (C : Set ReflectedAreaConvexity.P) (hc : IsCompact C)
    (hstrict : StrictConvex ℝ C) (hint : (interior C).Nonempty)
    (hside : ∀ z∈C,0≤z.1) (hcontact : ∀ z∈C,z.1=0→z=0)
    (d : ReflectedAreaConvexity.P) (hd : d∈C) (hd₁ : 0<d.1)
    (γ : ℝ→ReflectedAreaConvexity.P) (hγ0 : γ 0=0) (hγ : HasDerivAt γ (0,1) 0)
    (hconst : ∀ᶠ t in nhds (0:ℝ), anchorArea C (γ t)=anchorArea C 0) :
    ∃ p q : ReflectedAreaConvexity.P, ∃ k : ℝ, Opposite C (tangentRead k) p q ∧
      tangentRead k p+tangentRead k q=0 ∧ p.1=q.1 := by
  obtain ⟨p,q,k,hpair,hp,hq,hbal,hs⟩ := balanced_tangent_pair C hc hstrict hint hside hcontact d hd hd₁
  have he := tangent_stationarity C hc hstrict.convex p q hpair.1 hpair.2.1 hp hq hside hs γ hγ0 hγ hconst
  exact ⟨p,q,k,hpair,hbal,he⟩

#print axioms tangent_extrema
#print axioms support_read_continuous
#print axioms balanced_tangent_pair
#print axioms normalized_smooth_tangent_gate
end SmoothBalancedSupport
