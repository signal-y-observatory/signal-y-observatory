import OneSidedSupport
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace BalancedSupportFaces
open ReflectedAreaConvexity SmoothTangentWitness SmoothAnchorStationarity
open SmoothBalancedSupport SharedEdgeVertexPair SmoothMidlineCriterion

/-- No unique contact is assumed at either of the two supporting
faces. The original signed readings and all extrema remain present. -/
def BalancedPair (C : Set P) (k : ℝ) (p q : P) : Prop :=
  p∈C ∧ q∈C ∧ tangentRead k p+tangentRead k q=0 ∧
    ∀ z∈C,tangentRead k q≤tangentRead k z ∧ tangentRead k z≤tangentRead k p

theorem balanced_support_witness (C : Set P) (k : ℝ) (p q : P)
    (hp : 0<p.1) (hq : 0<q.1) (h : BalancedPair C k p q) : supportsZero C p q := by
  have hD : 0<spanHeight p q := add_pos hp hq
  have hsum := h.2.2.1
  have hN : slopeNumerator 0 p q=spanHeight p q*k := by
    change (p.2-k*p.1)+(q.2-k*q.1)=0 at hsum
    unfold slopeNumerator spanHeight; nlinarith
  have hread (z : P) : supportRead 0 p q z=spanHeight p q*tangentRead k z := by
    unfold supportRead; rw [hN]; change _=spanHeight p q*(z.2-k*z.1); ring
  have hvals := source_support_values p q 0
  intro z hz
  have hbounds := h.2.2.2 z hz
  have hl := mul_le_mul_of_nonneg_left hbounds.1 hD.le
  have hu := mul_le_mul_of_nonneg_left hbounds.2 hD.le
  rw [← hread,← hread,hvals.2] at hl
  rw [← hread,← hread,hvals.1] at hu
  exact ⟨by linarith,hu⟩

/-- At an exposed anchor there is a balanced direction even if the
body is not strictly convex. Actual extreme faces are retained. -/
theorem balanced_faces_exist (C : Set P) (hc : IsCompact C)
    (hint : (interior C).Nonempty)
    (hside : ∀ z∈C,0≤z.1) (hcontact : ∀ z∈C,z.1=0→z=0)
    (d : P) (hd : d∈C) (hd₁ : 0<d.1) :
    ∃ p q : P, ∃ k : ℝ, BalancedPair C k p q ∧ 0<p.1 ∧ 0<q.1 := by
  have hn : C.Nonempty := hint.mono interior_subset
  obtain ⟨H,hH⟩ := (hc.image continuous_fst).exists_isGreatest (hn.image Prod.fst)
  have hH₁ : 0≤H := (hside d hd).trans (hH.2 ⟨d,hd,rfl⟩)
  have hheight (z : P) (hz : z∈C) : 0≤z.1 ∧ z.1≤H := ⟨hside z hz,hH.2 ⟨z,hz,rfl⟩⟩
  obtain ⟨B,hB⟩ := (hc.image (continuous_abs.comp continuous_snd)).exists_isGreatest (hn.image (abs ∘ Prod.snd))
  have hB₀ : 0≤B := (abs_nonneg d.2).trans (hB.2 ⟨d,hd,rfl⟩)
  have hlong (z : P) (hz : z∈C) : -B≤z.2 ∧ z.2≤B := abs_le.mp (hB.2 ⟨z,hz,rfl⟩)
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
  obtain ⟨p,hp,q,hq,hP,hQ,hbounds⟩ := tangent_extrema C hc hn k
  have hsum : tangentRead k p+tangentRead k q=0 := by rw [hP,hQ]; exact hk
  have hpair : BalancedPair C k p q := by
    refine ⟨hp,hq,hsum,?_⟩
    intro z hz
    rw [hP,hQ]; exact hbounds z hz
  have hsep : tangentRead k q<tangentRead k p := by
    have hle := (hpair.2.2.2 q hq).2
    apply lt_of_le_of_ne hle
    intro he
    obtain ⟨z,hz⟩ := hint
    have hmin := (hpair.2.2.2 z (interior_subset hz)).1
    have hmax := (hpair.2.2.2 z (interior_subset hz)).2
    have hEq : tangentRead k z=tangentRead k p := by linarith
    exact interior_not_max C (tangentRead k) ⟨(0,1),by change 1-k*0≠0; norm_num⟩ z hz
      (fun x hx=>hEq.symm ▸ (hpair.2.2.2 x hx).2)
  have hp₁ : 0<p.1 := by
    apply lt_of_le_of_ne (hside p hp)
    intro he
    have h0 := hcontact p hp he.symm
    rw [h0,map_zero] at hsum hsep; linarith
  have hq₁ : 0<q.1 := by
    apply lt_of_le_of_ne (hside q hq)
    intro he
    have h0 := hcontact q hq he.symm
    rw [h0,map_zero] at hsum hsep; linarith
  exact ⟨p,q,k,hpair,hp₁,hq₁⟩

/-- If stationarity holds at an anchor and a balanced pair has positive
transverse heights, every point of each actual supporting face equals
its recovered endpoint. Mix even zero-height contacts with a positive
one so the same area gate applies, without discarding boundary sites. -/
theorem equal_height_faces_singleton (C : Set P) (hv : Convex ℝ C)
    (hside : ∀ z∈C,0≤z.1) (k : ℝ) (p q : P)
    (hp : 0<p.1) (hq : 0<q.1) (h : BalancedPair C k p q)
    (hgate : ∀ a b : P, 0<a.1 → 0<b.1 → BalancedPair C k a b → a.1=b.1) :
    p.1=q.1 ∧
      (∀ z∈C,tangentRead k z=tangentRead k p→z=p) ∧
      (∀ z∈C,tangentRead k z=tangentRead k q→z=q) := by
  have he := hgate p q hp hq h
  have hmix (a z : P) (ha : a∈C) (hz : z∈C) (hapos : 0<a.1) (hread : tangentRead k z=tangentRead k a) :
      ∃ m∈C, 0<m.1 ∧ tangentRead k m=tangentRead k a ∧ m.1=(a.1+z.1)/2 := by
    let m := (1/2:ℝ) • a+(1/2:ℝ) • z
    have hm := hv ha hz (show 0≤(1/2:ℝ) by norm_num) (show 0≤(1/2:ℝ) by norm_num)
      (show (1/2:ℝ)+1/2=1 by norm_num)
    have hm₁ : m.1=(a.1+z.1)/2 := by change (1/2)*a.1+(1/2)*z.1=_; ring
    have hmR : tangentRead k m=tangentRead k a := by
      unfold m; rw [map_add,map_smul,map_smul,hread]; simp; ring
    exact ⟨m,hm,by rw [hm₁]; linarith [hside z hz],hmR,hm₁⟩
  have hrecover (a z : P) (hheight : z.1=a.1) (hread : tangentRead k z=tangentRead k a) : z=a := by
    apply Prod.ext hheight
    change z.2-k*z.1=a.2-k*a.1 at hread
    rw [hheight] at hread; linarith
  refine ⟨he,?_,?_⟩
  · intro z hz hr
    obtain ⟨m,hm,hmpos,hmR,hm₁⟩ := hmix p z h.1 hz hp hr
    have hAB : BalancedPair C k m q := ⟨hm,h.2.1,by rw [hmR]; exact h.2.2.1,
      fun a ha=>by rw [hmR]; exact h.2.2.2 a ha⟩
    have e := hgate m q hmpos hq hAB
    exact hrecover p z (by linarith) hr
  · intro z hz hr
    obtain ⟨m,hm,hmpos,hmR,hm₁⟩ := hmix q z h.2.1 hz hq hr
    have hAB : BalancedPair C k p m := ⟨h.1,hm,by rw [hmR]; exact h.2.2.1,
      fun a ha=>by rw [hmR]; exact h.2.2.2 a ha⟩
    have e := hgate p m hp hmpos hAB
    exact hrecover q z (by linarith) hr

/-- In a one-sided tangent chart, every actual pair of positive-height
face sites satisfies the signed inequality. -/
theorem one_sided_face_order (C : Set P) (hc : IsCompact C) (hv : Convex ℝ C)
    (hside : ∀ z∈C,0≤z.1) (k : ℝ)
    (s : ℝ) (hsign : s=1 ∨ s= -1) (γ : ℝ→P) (hg : γ 0=0)
    (hd : HasDerivWithinAt γ (0,s) (Ici 0) 0)
    (hconst : ∀ᶠ t in 𝓝[Ici (0:ℝ)] 0, anchorArea C (γ t)=anchorArea C 0)
    (p q : P) (hp : 0<p.1) (hq : 0<q.1) (h : BalancedPair C k p q) :
    s*(p.1-q.1)≤0 :=
  OneSidedSupport.one_sided_stationarity C hc hv p q h.1 h.2.1 hp hq hside
    (balanced_support_witness C k p q hp hq h) s hsign γ hg hd hconst

theorem paired_paths_faces_singleton (C : Set P) (hc : IsCompact C) (hv : Convex ℝ C)
    (hside : ∀ z∈C,0≤z.1) (k : ℝ) (p q : P)
    (hp : 0<p.1) (hq : 0<q.1) (h : BalancedPair C k p q)
    (γ δ : ℝ→P) (hg : γ 0=0) (hδ : δ 0=0)
    (hd : HasDerivWithinAt γ (0,1) (Ici 0) 0)
    (hd' : HasDerivWithinAt δ (0,-1) (Ici 0) 0)
    (hconst : ∀ᶠ t in 𝓝[Ici (0:ℝ)] 0, anchorArea C (γ t)=anchorArea C 0)
    (hconst' : ∀ᶠ t in 𝓝[Ici (0:ℝ)] 0, anchorArea C (δ t)=anchorArea C 0) :
    p.1=q.1 ∧
      (∀ z∈C,tangentRead k z=tangentRead k p→z=p) ∧
      (∀ z∈C,tangentRead k z=tangentRead k q→z=q) := by
  apply equal_height_faces_singleton C hv hside k p q hp hq h
  intro a b ha hb hab
  exact OneSidedSupport.paired_one_sided_stationarity C hc hv a b hab.1 hab.2.1 ha hb hside
    (balanced_support_witness C k a b ha hb hab) γ δ hg hδ hd hd' hconst hconst'

#print axioms balanced_support_witness
#print axioms balanced_faces_exist
#print axioms equal_height_faces_singleton
#print axioms one_sided_face_order
#print axioms paired_paths_faces_singleton
end BalancedSupportFaces
