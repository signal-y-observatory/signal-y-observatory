import OppositeRegularTangent
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.BoundedVariation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.LocallyConvex.Separation
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace FullOppositeLocus
open ReflectedAreaConvexity SharedEdgeVertexPair QuadrilateralEdgeStrip
open SmoothMidlineReciprocity CornerInverse OppositeContactBranch FlatAnchorRecovery
abbrev P := ReflectedAreaConvexity.P

/-- Separation gives an actual nonzero supporting normal at any
original boundary contact. -/
theorem frontier_support (C : Set P) (hv : Convex ℝ C)
    (hint : (interior C).Nonempty) (r : P) (hr : r∈frontier C) :
    ∃ L : P→ₗ[ℝ]ℝ, (∃ d,L d≠0) ∧ ∀ z∈C,L z≤L r := by
  obtain ⟨f,hf,h⟩ := geometric_hahn_banach_of_nonempty_interior_point hv hr.2 hint
  refine ⟨f.toLinearMap,?_,h⟩
  by_contra! hn
  apply hf
  apply ContinuousLinearMap.ext
  intro z
  exact hn z

noncomputable def pairMidpoint (p q : P) : P := (p.1,(p.2+q.2)/2)

/-- The original midpoint is interior, rather than simply on the
boundary: the distinct paired sites lie on its vertical line,
and original sites occur strictly on both transverse sides. -/
theorem paired_midpoint_interior (C : Set P) (hv : Convex ℝ C)
    (hint : (interior C).Nonempty) (p q A B : P) (hp : p∈C) (hq : q∈C)
    (hA : A∈C) (hB : B∈C) (he : p.1=q.1) (hsep : q.2<p.2)
    (hleft : A.1<p.1) (hright : p.1<B.1) :
    pairMidpoint p q∈interior C := by
  by_contra hn
  obtain ⟨f,hf,h⟩ := geometric_hahn_banach_of_nonempty_interior_point hv hn hint
  let L := f.toLinearMap
  have hm : pairMidpoint p q=(1/2:ℝ) • p+(1/2:ℝ) • q := by
    apply Prod.ext
    · change p.1=1/2*p.1+1/2*q.1; rw [← he]; ring
    · change (p.2+q.2)/2=1/2*p.2+1/2*q.2; ring
  have hmp : L (pairMidpoint p q)=(L p+L q)/2 := by
    rw [hm,map_add,map_smul,map_smul]; simp [smul_eq_mul]; ring
  have hLp : L p≤L (pairMidpoint p q) := h p hp
  have hLq : L q≤L (pairMidpoint p q) := h q hq
  have heb : L p=L q := by linarith
  have hrp := linear_read L p
  have hrq := linear_read L q
  rw [← he] at hrq
  have hprod : (p.2-q.2)*L (0,1)=0 := by nlinarith only [hrp,hrq,heb]
  have hvert : L (0,1)=0 := (mul_eq_zero.mp hprod).resolve_left (ne_of_gt (sub_pos.mpr hsep))
  have hread (z : P) : L z=z.1*L (1,0) := by rw [linear_read,hvert,mul_zero,add_zero]
  have hA' : L A≤L (pairMidpoint p q) := h A hA
  have hB' : L B≤L (pairMidpoint p q) := h B hB
  rw [hread A,hread (pairMidpoint p q)] at hA'
  rw [hread B,hread (pairMidpoint p q)] at hB'
  change A.1*L (1,0)≤p.1*L (1,0) at hA'
  change B.1*L (1,0)≤p.1*L (1,0) at hB'
  have hhor : L (1,0)=0 := by
    by_contra hh
    rcases lt_or_gt_of_ne hh with hneg|hpos
    · nlinarith only [hA',mul_pos_of_neg_of_neg (sub_neg.mpr hleft) hneg]
    · nlinarith only [hB',mul_pos (sub_pos.mpr hright) hpos]
  apply hf
  apply ContinuousLinearMap.ext
  intro z
  change L z=0
  rw [hread,hhor,mul_zero]

/-- A Lipschitz reciprocal radial description around an interior
point. The gauge itself is globally Lipschitz along slope k;
its strictly positive reciprocal yields an actual boundary site
on every positive ray. -/
theorem radial_gauge_data (C : Set P) (hc : IsCompact C) (hv : Convex ℝ C)
    (m : P) (hm : m∈interior C) :
    ∃ g : ℝ→ℝ, (∃ K : NNReal,LipschitzWith K g) ∧ (∀ k,0<g k) ∧
      (∀ k, (m.1+(g k)⁻¹,m.2+(g k)⁻¹*k)∈frontier C) := by
  let f : P≃ᵃ[ℝ]P := AffineEquiv.constVAdd ℝ P m
  have hf (z : P) : f z=m+z := rfl
  have hf0 : f 0=m := by rw [hf,add_zero]
  let D := f.symm '' C
  have hDc : IsCompact D := hc.image (affine_continuous f.symm)
  have hDv : Convex ℝ D := hv.affine_image f.symm.toAffineMap
  have hD0 : (0:P)∈interior D := by
    change (0:P)∈interior ((affineHomeo f.symm) '' C)
    rw [← (affineHomeo f.symm).image_interior C]
    exact ⟨m,hm,by change f.symm m=0; rw [← hf0,f.symm_apply_apply]⟩
  have hDnh : D∈𝓝 (0:P) := mem_interior_iff_mem_nhds.mp hD0
  let g : ℝ→ℝ := fun k=>gauge D (1,k)
  obtain ⟨K,hK⟩ := hDv.lipschitz_gauge hDnh
  have hdir : LipschitzWith 1 (fun k : ℝ=>((1,k):P)) := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    rw [Prod.dist_eq]
    simp
  have hKg : LipschitzWith K g := by simpa [g,Function.comp_def] using hK.comp hdir
  have hpos (k : ℝ) : 0<g k := (gauge_pos (absorbent_nhds_zero hDnh) (hDc.isVonNBounded ℝ)).mpr (by simp)
  have hDC : f '' D=C := by unfold D; rw [image_image]; simp
  have hfFront : (affineHomeo f) '' frontier D=frontier C := by
    rw [(affineHomeo f).image_frontier]; change frontier (f '' D)=_; rw [hDC]
  refine ⟨g,⟨K,hKg⟩,hpos,?_⟩
  intro k
  have hx : (g k)⁻¹ • ((1,k):P)∈frontier D := by
    apply (gauge_eq_one_iff_mem_frontier hDv hDnh).mp
    rw [gauge_smul_of_nonneg (inv_nonneg.mpr (hpos k).le)]
    change (g k)⁻¹*g k=1
    exact inv_mul_cancel₀ (ne_of_gt (hpos k))
  rw [← hfFront]
  refine ⟨_,hx,?_⟩
  change f ((g k)⁻¹ • ((1,k):P))=_
  rw [hf]
  apply Prod.ext <;> simp [smul_eq_mul]

/-- The differentiable radial path has nonzero velocity: as the
slope changes the ordinate derivative includes the positive radius.
Thus the previous actual tangent theorem forces the derivative
of the scalar gauge to vanish. -/
theorem gauge_derivative_zero (C : Set P) (hc : IsCompact C)
    (hv : Convex ℝ C) (hint : (interior C).Nonempty)
    (hconst : ∃ V : ℝ≥0∞,∀ z∈frontier C,volume (hullAt C z)=V)
    (p q : P) (hp : p∈C) (hq : q∈C) (hp₁ : 0<p.1) (hq₁ : 0<q.1)
    (he : p.1=q.1) (hs : pairSupports C p q)
    (g : ℝ→ℝ) (hpos : ∀ k,0<g k)
    (hfront : ∀ k,(p.1+(g k)⁻¹,(p.2+q.2)/2+(g k)⁻¹*k)∈frontier C)
    (k : ℝ) (hklo : edgeSlope p q 1<k) (hkhi : k<edgeSlope p q 0)
    (hgd : DifferentiableAt ℝ g k) : HasDerivAt g 0 k := by
  let t := inverseAnchor p q k
  have hD : 0<spanHeight p q := add_pos hp₁ hq₁
  have ht : 0<t := by
    have hh := (lt_div_iff₀ hD).mp (show k<slopeNumerator 0 p q/spanHeight p q from hkhi)
    unfold t inverseAnchor edgeSlope slopeNumerator at *
    linarith
  have ht' : t<1 := by
    have hh := (div_lt_iff₀ hD).mp (show slopeNumerator 1 p q/spanHeight p q<k from hklo)
    unfold t inverseAnchor edgeSlope slopeNumerator at *
    linarith
  have htk : edgeSlope p q t=k := ((inverse_anchor_equiv p q hD k t).mp rfl).symm
  let ρ : ℝ→ℝ := fun k=>(g k)⁻¹
  let e := -(deriv g k)/(g k)^2
  have heρ : HasDerivAt ρ e k := hgd.hasDerivAt.inv (ne_of_gt (hpos k))
  let γ : ℝ→P := fun s=>(p.1+ρ s,(p.2+q.2)/2+ρ s*s)
  let v : P := (e,e*k+ρ k)
  have hγ : HasDerivAt γ v k := by
    have h₁ := heρ.const_add p.1
    have h₂ := (heρ.mul (hasDerivAt_id k)).const_add ((p.2+q.2)/2)
    simpa [γ,v,Function.comp_def,add_comm,add_left_comm,add_assoc] using h₁.prodMk h₂
  have hvn : v≠0 := by
    intro hh
    have h₁ := congrArg Prod.fst hh
    have h₂ := congrArg Prod.snd hh
    change e=0 at h₁
    change e*k+ρ k=0 at h₂
    rw [h₁,zero_mul,zero_add] at h₂
    exact (ne_of_gt (inv_pos.mpr (hpos k))) h₂
  let r := γ k
  have hr : r=midlinePoint t (edgeSlope p q t) (p.1+ρ k) := by
    rw [htk]
    apply Prod.ext
    · rfl
    · change (p.2+q.2)/2+ρ k*k=t+k*(p.1+ρ k)
      unfold t inverseAnchor spanHeight
      rw [← he]; ring
  obtain ⟨L,hLn,hL⟩ := frontier_support C hv hint r (hfront k)
  have hzero := OppositeRegularTangent.regular_opposite_contact_vertical C hc hv hint hconst
    p q hp hq hp₁ hq₁ he hs t ht ht' (p.1+ρ k) r hr L hLn hL γ k v hvn rfl hγ hfront
  change e=0 at hzero
  have hgd0 : deriv g k=0 := by
    unfold e at hzero
    have h := (div_eq_zero_iff.mp hzero).resolve_right (pow_ne_zero _ (ne_of_gt (hpos k)))
    linarith
  simpa only [hgd0] using hgd.hasDerivAt

/-- The zero derivative holds almost everywhere on the assigned
slope interval; Lipschitz absolute continuity, not an assumption
that the boundary is everywhere smooth, gives a single gauge
value on the entire closed interval. -/
theorem radial_gauge_constant (C : Set P) (hc : IsCompact C)
    (hv : Convex ℝ C) (hint : (interior C).Nonempty)
    (hconst : ∃ V : ℝ≥0∞,∀ z∈frontier C,volume (hullAt C z)=V)
    (p q : P) (hp : p∈C) (hq : q∈C) (hp₁ : 0<p.1) (hq₁ : 0<q.1)
    (he : p.1=q.1) (hs : pairSupports C p q)
    (g : ℝ→ℝ) (K : NNReal) (hK : LipschitzWith K g) (hpos : ∀ k,0<g k)
    (hfront : ∀ k,(p.1+(g k)⁻¹,(p.2+q.2)/2+(g k)⁻¹*k)∈frontier C) :
    ∃ G : ℝ, 0<G ∧ ∀ k∈Icc (edgeSlope p q 1) (edgeSlope p q 0), g k=G := by
  let a := edgeSlope p q 1
  let b := edgeSlope p q 0
  have hD : 0<spanHeight p q := add_pos hp₁ hq₁
  have hab : a<b := by
    unfold a b edgeSlope
    apply (div_lt_div_iff_of_pos_right hD).mpr
    unfold slopeNumerator; linarith
  have hdiff := hK.ae_differentiableAt_real
  have hne (c : ℝ) : ∀ᵐ k : ℝ ∂volume, k≠c := by rw [ae_iff]; simp
  have hzero : ∀ᵐ k : ℝ ∂volume, k∈uIcc a b → HasDerivAt g 0 k := by
    filter_upwards [hdiff,hne a,hne b] with k hk hka hkb hkI
    rw [uIcc_of_le hab.le] at hkI
    exact gauge_derivative_zero C hc hv hint hconst p q hp hq hp₁ hq₁ he hs g hpos hfront k
      (lt_of_le_of_ne hkI.1 hka.symm) (lt_of_le_of_ne hkI.2 hkb) hk
  have hAC : AbsolutelyContinuousOnInterval g a b := hK.lipschitzOnWith.absolutelyContinuousOnInterval
  obtain ⟨G,hG⟩ := hAC.const_of_ae_hasDerivAt_zero hzero
  have hGa := hG a (by simp)
  refine ⟨G,by rw [← hGa]; exact hpos a,?_⟩
  intro k hk
  exact hG k (by rw [uIcc_of_le hab.le]; exact hk)

/-- Full opposite contact locus lies on one actual supporting line.
The original pair is retained and the entire slope interval is
covered, including its endpoint directions. -/
theorem opposite_locus_straight (C : Set P) (hc : IsCompact C)
    (hv : Convex ℝ C) (hint : (interior C).Nonempty)
    (hside : ∀ z∈C,0≤z.1) (hzero : ∀ z∈C,z.1=0→0≤z.2 ∧ z.2≤1)
    (hA : (0,0)∈C) (hB : (0,1)∈C)
    (hconst : ∃ V : ℝ≥0∞,∀ z∈frontier C,volume (hullAt C z)=V)
    (p q : P) (hp : p∈C) (hq : q∈C) (hp₁ : 0<p.1) (hq₁ : 0<q.1)
    (he : p.1=q.1) (hs : pairSupports C p q) :
    ∃ R : ℝ, p.1<R ∧ (∀ z∈C,z.1≤R) ∧
      ∀ k∈Icc (edgeSlope p q 1) (edgeSlope p q 0),
        midlinePoint (inverseAnchor p q k) k R∈frontier C ∧
        (∀ x : ℝ, midlinePoint (inverseAnchor p q k) k x∈C ↔ 0≤x ∧ x≤R) := by
  obtain ⟨z,hz,hzgt⟩ := paired_chord_not_far_support C hc hv hint hB p q hp hq hp₁ he hs hconst
  have hsep : q.2<p.2 := by linarith [chord_length_lower C p q hp₁ he hs hB]
  have hm := paired_midpoint_interior C hv hint p q (0,0) z hp hq hA hz he hsep hp₁ hzgt
  obtain ⟨g,⟨K,hK⟩,hpos,hfront⟩ := radial_gauge_data C hc hv (pairMidpoint p q) hm
  change ∀ k,(p.1+(g k)⁻¹,(p.2+q.2)/2+(g k)⁻¹*k)∈frontier C at hfront
  obtain ⟨G,hG,hconstG⟩ := radial_gauge_constant C hc hv hint hconst p q hp hq hp₁ hq₁ he hs g K hK hpos hfront
  let R := p.1+G⁻¹
  have hR : p.1<R := by unfold R; linarith [inv_pos.mpr hG]
  have hR₀ : 0<R := hp₁.trans hR
  let a := edgeSlope p q 1
  let b := edgeSlope p q 0
  have hD : 0<spanHeight p q := add_pos hp₁ hq₁
  have hab : a<b := by
    unfold a b edgeSlope
    apply (div_lt_div_iff_of_pos_right hD).mpr
    unfold slopeNumerator; linarith
  have hcontact (k : ℝ) (hk : k∈Icc a b) :
      midlinePoint (inverseAnchor p q k) k R∈frontier C := by
    have h := hfront k
    rw [hconstG k hk] at h
    have eq : midlinePoint (inverseAnchor p q k) k R=
        (p.1+G⁻¹,(p.2+q.2)/2+G⁻¹*k) := by
      apply Prod.ext
      · rfl
      · change inverseAnchor p q k+k*(p.1+G⁻¹)=(p.2+q.2)/2+G⁻¹*k
        unfold inverseAnchor spanHeight; rw [← he]; ring
    rwa [eq]
  let X := fun k : ℝ=>midlinePoint (inverseAnchor p q k) k R
  have hx (k : ℝ) : X k=(R,(p.2+q.2)/2+G⁻¹*k) := by
    apply Prod.ext
    · rfl
    · change inverseAnchor p q k+k*(p.1+G⁻¹)=(p.2+q.2)/2+G⁻¹*k
      unfold inverseAnchor spanHeight; rw [← he]; ring
  have hmidK : (a+b)/2∈Icc a b := ⟨by linarith,by linarith⟩
  have hxmid : X ((a+b)/2)=(1/2:ℝ) • X a+(1/2:ℝ) • X b := by
    rw [hx,hx,hx]; apply Prod.ext <;> simp <;> ring
  obtain ⟨L,hLn,hL⟩ := frontier_support C hv hint (X ((a+b)/2)) (hcontact _ hmidK)
  have hXa : X a∈C := by
    have h := frontier_subset_closure (hcontact a ⟨le_rfl,hab.le⟩); rwa [hc.isClosed.closure_eq] at h
  have hXb : X b∈C := by
    have h := frontier_subset_closure (hcontact b ⟨hab.le,le_rfl⟩); rwa [hc.isClosed.closure_eq] at h
  have hLa := hL (X a) hXa
  have hLb := hL (X b) hXb
  have hLm : L (X ((a+b)/2))=(L (X a)+L (X b))/2 := by
    rw [hxmid,map_add,map_smul,map_smul]; simp [smul_eq_mul]; ring
  have hLab : L (X a)=L (X b) := by linarith
  have hLa' : L (X a)=R*L (1,0)+((p.2+q.2)/2+G⁻¹*a)*L (0,1) := by
    calc
      L (X a)=(X a).1*L (1,0)+(X a).2*L (0,1) := linear_read L _
      _ = _ := by rw [hx]
  have hLb' : L (X b)=R*L (1,0)+((p.2+q.2)/2+G⁻¹*b)*L (0,1) := by
    calc
      L (X b)=(X b).1*L (1,0)+(X b).2*L (0,1) := linear_read L _
      _ = _ := by rw [hx]
  have hprod : (G⁻¹*(b-a))*L (0,1)=0 := by
    nlinarith only [hLa',hLb',hLab]
  have hvert : L (0,1)=0 := (mul_eq_zero.mp hprod).resolve_left
    (ne_of_gt (mul_pos (inv_pos.mpr hG) (sub_pos.mpr hab)))
  have hread (z : P) : L z=z.1*L (1,0) := by rw [linear_read,hvert,mul_zero,add_zero]
  have hhor : 0<L (1,0) := by
    have h := hL (0,0) hA
    rw [hread (0,0),hread (X ((a+b)/2))] at h
    rw [hx] at h
    change 0*L (1,0)≤R*L (1,0) at h
    have hnon : 0≤L (1,0) := nonneg_of_mul_nonneg_right (by linarith : 0≤R*L (1,0)) hR₀
    apply lt_of_le_of_ne hnon
    intro hh
    obtain ⟨d,hd⟩ := hLn
    apply hd; rw [hread,← hh,mul_zero]
  have hglobal (z : P) (hz : z∈C) : z.1≤R := by
    have h := hL z hz
    rw [hread z,hread (X ((a+b)/2))] at h
    rw [hx] at h
    change z.1*L (1,0)≤R*L (1,0) at h
    exact le_of_mul_le_mul_right h hhor
  refine ⟨R,hR,hglobal,?_⟩
  intro k hk
  have hcR := hcontact k hk
  have hmemR := frontier_subset_closure hcR
  rw [hc.isClosed.closure_eq] at hmemR
  obtain ⟨S,hS,hbounds,hfrontS⟩ := inverse_slope_section C hc hv hside hzero hA hB p q hp hq hp₁ hq₁ he k hk
  have hmemS := frontier_subset_closure hfrontS
  rw [hc.isClosed.closure_eq] at hmemS
  have hSR : S≤R := hglobal _ hmemS
  have hRS : R≤S := ((hbounds R).mp hmemR).2
  rw [le_antisymm hSR hRS] at hbounds
  exact ⟨hcR,hbounds⟩

#print axioms frontier_support
#print axioms paired_midpoint_interior
#print axioms radial_gauge_data
#print axioms gauge_derivative_zero
#print axioms radial_gauge_constant
#print axioms opposite_locus_straight
end FullOppositeLocus
