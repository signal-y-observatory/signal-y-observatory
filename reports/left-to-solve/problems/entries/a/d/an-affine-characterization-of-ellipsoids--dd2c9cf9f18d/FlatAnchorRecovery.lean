import BalancedSupportFaces
import PolygonEqualSupportHeight
open Set MeasureTheory
open scoped ENNReal
namespace FlatAnchorRecovery
open ReflectedAreaConvexity SharedEdgeVertexPair SmoothBalancedSupport PolygonEqualSupportHeight

/-- Balance at a point of the original segment, without translating
or replacing any original member of either support face. -/
def CenteredBalanced (C : Set P) (t k : ℝ) (p q : P) : Prop :=
  p∈C ∧ q∈C ∧ tangentRead k p+tangentRead k q=2*t ∧
    ∀ z∈C,tangentRead k q≤tangentRead k z ∧ tangentRead k z≤tangentRead k p

noncomputable def edgeSlope (p q : P) (t : ℝ) : ℝ :=
  slopeNumerator t p q/spanHeight p q

theorem edge_support_read (p q z : P) (t : ℝ) (hD : 0<spanHeight p q) :
    supportRead t p q z=spanHeight p q*tangentRead (edgeSlope p q t) z := by
  change spanHeight p q*z.2-slopeNumerator t p q*z.1=
    spanHeight p q*(z.2-edgeSlope p q t*z.1)
  unfold edgeSlope
  field_simp

/-- Every strictly interior anchor of a constant-area edge has
the same actual source pair, with the two supporting faces
singletons by the independent endpoint readings. -/
theorem shared_pair_centered (C : Set P) (p q : P) (hp : p∈C) (hq : q∈C)
    (hp₁ : 0<p.1) (hq₁ : 0<q.1) (hs : pairSupports C p q)
    (t : ℝ) (ht : 0<t) (ht' : t<1) :
    CenteredBalanced C t (edgeSlope p q t) p q ∧
      (∀ z∈C,tangentRead (edgeSlope p q t) z=tangentRead (edgeSlope p q t) p→z=p) ∧
      (∀ z∈C,tangentRead (edgeSlope p q t) z=tangentRead (edgeSlope p q t) q→z=q) := by
  have hD : 0<spanHeight p q := add_pos hp₁ hq₁
  have hread := fun z=>edge_support_read p q z t hD
  have hvals := source_support_values p q t
  have hbal : tangentRead (edgeSlope p q t) p+tangentRead (edgeSlope p q t) q=2*t := by
    have h : spanHeight p q*(tangentRead (edgeSlope p q t) p+tangentRead (edgeSlope p q t) q-2*t)=0 := by
      nlinarith only [hvals.1,hvals.2,hread p,hread q]
    have hh := (mul_eq_zero.mp h).resolve_left (ne_of_gt hD)
    linarith
  have hbound (z : P) (hz : z∈C) : tangentRead (edgeSlope p q t) q≤tangentRead (edgeSlope p q t) z ∧
      tangentRead (edgeSlope p q t) z≤tangentRead (edgeSlope p q t) p := by
    have h := pair_supports_all_parameters C p q hs t ht.le ht'.le z hz
    rw [← hvals.2,← hvals.1,hread q,hread p,hread z] at h
    exact ⟨le_of_mul_le_mul_left h.1 hD,le_of_mul_le_mul_left h.2 hD⟩
  have hinterp (z : P) : supportRead t p q z=(1-t)*supportRead 0 p q z+t*supportRead 1 p q z := by
    unfold supportRead slopeNumerator; ring
  have hmax (z : P) (hz : z∈C) (he : tangentRead (edgeSlope p q t) z=tangentRead (edgeSlope p q t) p) : z=p := by
    have he' : supportRead t p q z=supportRead t p q p := by rw [hread,hread,he]
    rw [hinterp,hinterp] at he'
    have h₀ : supportRead 0 p q z≤supportRead 0 p q p := by
      rw [(source_support_values p q 0).1]; exact (hs 0 (by simp) z hz).2
    have h₁ : supportRead 1 p q z≤supportRead 1 p q p := by
      rw [(source_support_values p q 1).1]; exact (hs 1 (by simp) z hz).2
    have h₀e : supportRead 0 p q z=supportRead 0 p q p := by
      by_contra! hn
      have e := mul_pos (show 0<1-t by linarith) (sub_pos.mpr (lt_of_le_of_ne h₀ hn))
      nlinarith only [e,he',mul_nonneg ht.le (sub_nonneg.mpr h₁)]
    have h₁e : supportRead 1 p q z=supportRead 1 p q p := by
      rw [h₀e] at he'
      have hh : t*(supportRead 1 p q z-supportRead 1 p q p)=0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (ne_of_gt ht))
    exact two_supports_injective p q z p hD h₀e h₁e
  have hmin (z : P) (hz : z∈C) (he : tangentRead (edgeSlope p q t) z=tangentRead (edgeSlope p q t) q) : z=q := by
    have he' : supportRead t p q z=supportRead t p q q := by rw [hread,hread,he]
    rw [hinterp,hinterp] at he'
    have h₀ : supportRead 0 p q q≤supportRead 0 p q z := by
      rw [(source_support_values p q 0).2]; exact (hs 0 (by simp) z hz).1
    have h₁ : supportRead 1 p q q≤supportRead 1 p q z := by
      rw [(source_support_values p q 1).2]; exact (hs 1 (by simp) z hz).1
    have h₀e : supportRead 0 p q q=supportRead 0 p q z := by
      by_contra! hn
      have e := mul_pos (show 0<1-t by linarith) (sub_pos.mpr (lt_of_le_of_ne h₀ hn))
      nlinarith only [e,he',mul_nonneg ht.le (sub_nonneg.mpr h₁)]
    have h₁e : supportRead 1 p q q=supportRead 1 p q z := by
      rw [← h₀e] at he'
      have hh : t*(supportRead 1 p q q-supportRead 1 p q z)=0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (ne_of_gt ht))
    exact two_supports_injective p q z q hD h₀e.symm h₁e.symm
  exact ⟨⟨hp,hq,hbal,hbound⟩,hmax,hmin⟩

/-- Positive heights make the balanced slope unique, even against
alternative pairs with one or both sites lying on the anchor line. -/
theorem centered_slope_unique (C : Set P) (hside : ∀ z∈C,0≤z.1)
    (t k l : ℝ) (p q a b : P) (hp : 0<p.1) (hq : 0<q.1)
    (h : CenteredBalanced C t k p q) (h' : CenteredBalanced C t l a b) : k=l := by
  have hbal := h.2.2.1
  have hbal' := h'.2.2.1
  change (p.2-k*p.1)+(q.2-k*q.1)=2*t at hbal
  change (a.2-l*a.1)+(b.2-l*b.1)=2*t at hbal'
  by_contra hn
  rcases lt_or_gt_of_ne hn with hkl|hlk
  · have hb := (h.2.2.2 a h'.1).2
    have hq' := (h'.2.2.2 q h.2.1).1
    change a.2-k*a.1≤p.2-k*p.1 at hb
    change b.2-l*b.1≤q.2-l*q.1 at hq'
    nlinarith only [hb,hq',hbal,hbal',mul_nonneg (sub_nonneg.mpr hkl.le) (hside a h'.1),
      mul_pos (sub_pos.mpr hkl) hq]
  · have hp' := (h'.2.2.2 p h.1).2
    have hb := (h.2.2.2 b h'.2.1).1
    change p.2-l*p.1≤a.2-l*a.1 at hp'
    change q.2-k*q.1≤b.2-k*b.1 at hb
    nlinarith only [hp',hb,hbal,hbal',mul_nonneg (sub_nonneg.mpr hlk.le) (hside b h'.2.1),
      mul_pos (sub_pos.mpr hlk) hp]

/-- Actual constant reflected area along a maximal supporting
segment closes the zero-height branch at all its interior anchors:
the balanced direction and both original contact sites are unique. -/
theorem constant_edge_full_recovery (C : Set P) (hc : IsCompact C)
    (hv : Convex ℝ C) (hint : (interior C).Nonempty)
    (hside : ∀ p∈C,0≤p.1) (hzero : ∀ p∈C,p.1=0→0≤p.2 ∧ p.2≤1)
    (hA : (0,0)∈C) (hB : (0,1)∈C)
    (hmid : volume (reflectedHull C 0 (1/2))=volume (reflectedHull C 0 0))
    (harea : volume (reflectedHull C 0 0)=volume (reflectedHull C 0 1)) :
    ∃ p q : P, p∈C ∧ q∈C ∧ 0<p.1 ∧ 0<q.1 ∧ p.1=q.1 ∧ pairSupports C p q ∧
      ∀ t : ℝ, 0<t → t<1 →
        CenteredBalanced C t (edgeSlope p q t) p q ∧
          ∀ k : ℝ, ∀ a b : P, CenteredBalanced C t k a b →
            k=edgeSlope p q t ∧ a=p ∧ b=q := by
  obtain ⟨p,hp,q,hq,hp₁,hq₁,he,hs⟩ := normalized_equal_height C hc hv hint hside hzero hA hB hmid harea
  refine ⟨p,q,hp,hq,hp₁,hq₁,he,hs,?_⟩
  intro t ht ht'
  obtain ⟨h,hmax,hmin⟩ := shared_pair_centered C p q hp hq hp₁ hq₁ hs t ht ht'
  refine ⟨h,?_⟩
  intro k a b hab
  have hk := (centered_slope_unique C hside t (edgeSlope p q t) k p q a b hp₁ hq₁ h hab).symm
  subst k
  exact ⟨rfl,hmax a hab.1 (le_antisymm ((h.2.2.2 a hab.1).2) ((hab.2.2.2 p hp).2)),
    hmin b hab.2.1 (le_antisymm ((hab.2.2.2 q hq).1) ((h.2.2.2 b hab.2.1).1))⟩

/-- Distinct interior anchors produce distinct supporting slopes,
so the recovered endpoints are genuine corners, not smooth contacts. -/
theorem edge_slope_injective (p q : P) (hD : 0<spanHeight p q) :
    Function.Injective (edgeSlope p q) := by
  intro s t h
  unfold edgeSlope at h
  have he := (div_left_inj' (ne_of_gt hD)).mp h
  unfold slopeNumerator at he
  linarith

theorem two_normals_no_regular_curve (C : Set P) (p : P) (k l : ℝ)
    (hne : k≠l)
    (hk : (∀ z∈C,tangentRead k z≤tangentRead k p) ∨ (∀ z∈C,tangentRead k p≤tangentRead k z))
    (hl : (∀ z∈C,tangentRead l z≤tangentRead l p) ∨ (∀ z∈C,tangentRead l p≤tangentRead l z))
    (γ : ℝ→P) (a : ℝ) (v : P) (hγ : HasDerivAt γ v a)
    (ha : γ a=p) (hmem : ∀ z,γ z∈C) : v=0 := by
  have hzero (m : ℝ) (ht : (∀ z∈C,tangentRead m z≤tangentRead m p) ∨ (∀ z∈C,tangentRead m p≤tangentRead m z)) : tangentRead m v=0 := by
    have h := (SmoothSupportNormal.continuousRead (tangentRead m)).hasFDerivAt.comp_hasDerivAt a hγ
    have hd : HasDerivAt (fun x=>tangentRead m (γ x)) (tangentRead m v) a := by
      simpa only [Function.comp_def,SmoothSupportNormal.continuousRead_apply] using h
    rcases ht with hmax|hmin
    · have hm : IsLocalMax (fun x=>tangentRead m (γ x)) a :=
        Filter.Eventually.of_forall (fun z=>by change tangentRead m (γ z)≤tangentRead m (γ a); rw [ha]; exact hmax (γ z) (hmem z))
      exact hm.hasDerivAt_eq_zero hd
    · have hm : IsLocalMin (fun x=>tangentRead m (γ x)) a :=
        Filter.Eventually.of_forall (fun z=>by change tangentRead m (γ a)≤tangentRead m (γ z); rw [ha]; exact hmin (γ z) (hmem z))
      exact hm.hasDerivAt_eq_zero hd
  have h₁ := hzero k hk
  have h₂ := hzero l hl
  change v.2-k*v.1=0 at h₁
  change v.2-l*v.1=0 at h₂
  have hprod : (k-l)*v.1=0 := by nlinarith only [h₁,h₂]
  have hx := (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hne)
  have hy : v.2=0 := by rw [hx,mul_zero,sub_zero] at h₁; exact h₁
  exact Prod.ext hx hy

theorem shared_edge_recovers_corner (C : Set P) (p q : P)
    (hp : p∈C) (hq : q∈C) (hp₁ : 0<p.1) (hq₁ : 0<q.1)
    (hs : pairSupports C p q)
    (γ : ℝ→P) (a : ℝ) (v : P) (hγ : HasDerivAt γ v a)
    (ha : γ a=p ∨ γ a=q) (hmem : ∀ z,γ z∈C) : v=0 := by
  obtain ⟨h₁,_,_⟩ := shared_pair_centered C p q hp hq hp₁ hq₁ hs (1/3) (by norm_num) (by norm_num)
  obtain ⟨h₂,_,_⟩ := shared_pair_centered C p q hp hq hp₁ hq₁ hs (2/3) (by norm_num) (by norm_num)
  have hD : 0<spanHeight p q := add_pos hp₁ hq₁
  have hne : edgeSlope p q (1/3)≠edgeSlope p q (2/3) :=
    fun h=> (by norm_num : (1/3:ℝ)≠2/3) (edge_slope_injective p q hD h)
  rcases ha with ha|ha
  · exact two_normals_no_regular_curve C p _ _ hne (Or.inl (fun z hz=>(h₁.2.2.2 z hz).2))
      (Or.inl (fun z hz=>(h₂.2.2.2 z hz).2)) γ a v hγ ha hmem
  · exact two_normals_no_regular_curve C q _ _ hne (Or.inr (fun z hz=>(h₁.2.2.2 z hz).1))
      (Or.inr (fun z hz=>(h₂.2.2.2 z hz).1)) γ a v hγ ha hmem

#print axioms edge_support_read
#print axioms shared_pair_centered
#print axioms centered_slope_unique
#print axioms constant_edge_full_recovery
#print axioms edge_slope_injective
#print axioms two_normals_no_regular_curve
#print axioms shared_edge_recovers_corner
end FlatAnchorRecovery
