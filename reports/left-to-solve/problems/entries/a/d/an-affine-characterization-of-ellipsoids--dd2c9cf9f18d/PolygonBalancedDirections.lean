import HexagonShortExclusion

open Set MeasureTheory
open scoped ENNReal
namespace PolygonBalancedDirections
open ReflectedAreaConvexity ReflectedAreaEquality ReflectedSupportingEdge
open SharedEdgeVertexPair QuadrilateralEdgeStrip PentagonPairRestriction

def slopeRead (k : ℝ) (z : P) : ℝ := z.2-k*z.1

/-- The line through the boundary anchor is halfway between two
opposite supporting lines in this direction. Keep both actual extrema. -/
def balancedSlope (C : Set P) (t k : ℝ) : Prop :=
  ∃ p∈C, ∃ q∈C, slopeRead k p+slopeRead k q=2*t ∧
    ∀ z∈C, slopeRead k q≤slopeRead k z ∧ slopeRead k z≤slopeRead k p

/-- If two different balancing directions are possible at one anchor
on a supporting edge, the actual edge endpoints already span a strip. -/
theorem two_balanced_slopes_strip (C : Set P) (t k l : ℝ) (hkl : k<l)
    (hside : ∀ z∈C, 0≤z.1)
    (hzero : ∀ z∈C, z.1=0→0≤z.2 ∧ z.2≤1)
    (_hA : (0,0)∈C) (_hB : (0,1)∈C)
    (hk : balancedSlope C t k) (hl : balancedSlope C t l) :
    ∀ z∈C, 0≤z.2-k*z.1 ∧ z.2-k*z.1≤1 := by
  obtain ⟨p,hp,q,hq,hbal,hbounds⟩ := hk
  obtain ⟨r,hr,s,hs,hbal',hbounds'⟩ := hl
  have hmono (z : P) (hz : z∈C) : slopeRead l z≤slopeRead k z := by
    unfold slopeRead
    nlinarith only [mul_le_mul_of_nonneg_right hkl.le (hside z hz)]
  have hmax : slopeRead l r≤slopeRead k p := (hmono r hr).trans (hbounds r hr).2
  have hmin : slopeRead l s≤slopeRead k q := (hbounds' q hq).1.trans (hmono q hq)
  have hmaxeq : slopeRead l r=slopeRead k p := by linarith
  have hmineq : slopeRead l s=slopeRead k q := by linarith
  have hre : slopeRead l r=slopeRead k r := le_antisymm (hmono r hr)
    (by rw [hmaxeq]; exact (hbounds r hr).2)
  have hqe : slopeRead l q=slopeRead k q := le_antisymm (hmono q hq)
    (by rw [← hmineq]; exact (hbounds' q hq).1)
  have hheight (z : P) (he : slopeRead l z=slopeRead k z) : z.1=0 := by
    have hprod : (l-k)*z.1=0 := by unfold slopeRead at he; nlinarith
    exact (mul_eq_zero.mp hprod).resolve_left (ne_of_gt (sub_pos.mpr hkl))
  have hr0 := hheight r hre
  have hq0 := hheight q hqe
  have hrb := (hzero r hr hr0).2
  have hqb := (hzero q hq hq0).1
  have h₁ : slopeRead k p≤1 := by rw [← hmaxeq]; simp [slopeRead,hr0,hrb]
  have h₂ : 0≤slopeRead k q := by simp [slopeRead,hq0,hqb]
  intro z hz
  exact ⟨h₂.trans (hbounds z hz).1,(hbounds z hz).2.trans h₁⟩

/-- Under constant boundary area no anchor on an actual edge may have
two different balanced slopes. This is independent of polygon size. -/
theorem balanced_slope_unique (C : Set P) (hc : IsCompact C) (hv : Convex ℝ C)
    (hint : (interior C).Nonempty) (hconst : constantBoundary C)
    (hside : ∀ z∈C, 0≤z.1)
    (hzero : ∀ z∈C, z.1=0→0≤z.2 ∧ z.2≤1)
    (hA : (0,0)∈C) (hB : (0,1)∈C)
    (t k l : ℝ) (hk : balancedSlope C t k) (hl : balancedSlope C t l) : k=l := by
  have hsh := constant_gives_center_shared C hc hv hint hconst hside hA hB
  rcases lt_trichotomy k l with h|h|h
  · exact (strip_obstructs_shared C hv k hside
      (two_balanced_slopes_strip C t k l h hside hzero hA hB hk hl) hA hB hsh).elim
  · exact h
  · exact (strip_obstructs_shared C hv l hside
      (two_balanced_slopes_strip C t l k h hside hzero hA hB hl hk) hA hB hsh).elim

/-- The shared pair supplies a balanced slope at every parameter,
including the interior of the original edge. -/
theorem pair_balanced_slope (C : Set P) (p q : P) (hp : p∈C) (hq : q∈C)
    (hD : 0<spanHeight p q) (hs : pairSupports C p q)
    (t : ℝ) (ht : 0≤t) (ht' : t≤1) :
    balancedSlope C t (slopeNumerator t p q/spanHeight p q) := by
  let k := slopeNumerator t p q/spanHeight p q
  have he (z : P) : spanHeight p q*slopeRead k z=supportRead t p q z := by
    unfold slopeRead supportRead k
    have hd : spanHeight p q*(slopeNumerator t p q/spanHeight p q)=slopeNumerator t p q := by
      field_simp [ne_of_gt hD]
    calc
      _ = spanHeight p q*z.2-(spanHeight p q*(slopeNumerator t p q/spanHeight p q))*z.1 := by ring
      _ = _ := by rw [hd]
  have hpq := source_support_values p q t
  refine ⟨p,hp,q,hq,?_ ,?_⟩
  · have hsum : spanHeight p q*(slopeRead k p+slopeRead k q)=spanHeight p q*(2*t) := by
      rw [mul_add,he,he,hpq.1,hpq.2]
      ring
    exact mul_left_cancel₀ (ne_of_gt hD) hsum
  · intro z hz
    have h := pair_supports_all_parameters C p q hs t ht ht' z hz
    exact ⟨le_of_mul_le_mul_left (by rw [he,he,hpq.2]; exact h.1) hD,
      le_of_mul_le_mul_left (by rw [he,he,hpq.1]; exact h.2) hD⟩

/-- At an interior anchor the two endpoint supporting normals are
combined with strictly positive weights. Equality in the combined
reading forces equality in both independent original directions. -/
theorem pair_interior_unique_support (C : Set P) (p q : P)
    (hD : 0<spanHeight p q) (hs : pairSupports C p q)
    (t : ℝ) (ht : 0<t) (ht' : t<1) :
    ∀ z∈C,
      (supportRead t p q z=upperNumerator t p q → z=p) ∧
      (supportRead t p q z=2*t*spanHeight p q-upperNumerator t p q → z=q) := by
  intro z hz
  have h0 := hs 0 (by simp) z hz
  have h1 := hs 1 (by simp) z hz
  have hp0 := source_support_values p q 0
  have hp1 := source_support_values p q 1
  have hr (w : P) : supportRead t p q w=(1-t)*supportRead 0 p q w+t*supportRead 1 p q w := by
    unfold supportRead slopeNumerator; ring
  have htop (w : P) (hw : w∈C) :
      supportRead 0 p q w≤supportRead 0 p q p ∧ supportRead 1 p q w≤supportRead 1 p q p := by
    rw [hp0.1,hp1.1]; exact ⟨(hs 0 (by simp) w hw).2,(hs 1 (by simp) w hw).2⟩
  have hbot (w : P) (hw : w∈C) :
      supportRead 0 p q q≤supportRead 0 p q w ∧ supportRead 1 p q q≤supportRead 1 p q w := by
    rw [hp0.2,hp1.2]; exact ⟨(hs 0 (by simp) w hw).1,(hs 1 (by simp) w hw).1⟩
  have he := source_support_values p q t
  constructor
  · intro hh
    have hu := htop z hz
    rw [← he.1,hr,hr] at hh
    have hgap0 := mul_nonneg (show 0≤1-t by linarith) (sub_nonneg.mpr hu.1)
    have hgap1 := mul_nonneg ht.le (sub_nonneg.mpr hu.2)
    have hz0 : (1-t)*(supportRead 0 p q p-supportRead 0 p q z)=0 := by nlinarith only [hh,hgap0,hgap1]
    have hz1 : t*(supportRead 1 p q p-supportRead 1 p q z)=0 := by nlinarith only [hh,hgap0,hgap1]
    have he0 := (mul_eq_zero.mp hz0).resolve_left (ne_of_gt (sub_pos.mpr ht'))
    have he1 := (mul_eq_zero.mp hz1).resolve_left (ne_of_gt ht)
    exact two_supports_injective p q z p hD (by linarith) (by linarith)
  · intro hh
    have hu := hbot z hz
    rw [← he.2,hr,hr] at hh
    have hgap0 := mul_nonneg (show 0≤1-t by linarith) (sub_nonneg.mpr hu.1)
    have hgap1 := mul_nonneg ht.le (sub_nonneg.mpr hu.2)
    have hz0 : (1-t)*(supportRead 0 p q z-supportRead 0 p q q)=0 := by nlinarith only [hh,hgap0,hgap1]
    have hz1 : t*(supportRead 1 p q z-supportRead 1 p q q)=0 := by nlinarith only [hh,hgap0,hgap1]
    have he0 := (mul_eq_zero.mp hz0).resolve_left (ne_of_gt (sub_pos.mpr ht'))
    have he1 := (mul_eq_zero.mp hz1).resolve_left (ne_of_gt ht)
    exact two_supports_injective p q z q hD (by linarith) (by linarith)

def functionalBalanced (C : Set P) (x : P) (L : P →ₗ[ℝ] ℝ) : Prop :=
  ∃ p∈C, ∃ q∈C, L q<L p ∧ L p+L q=2*L x ∧
    ∀ z∈C, L q≤L z ∧ L z≤L p

theorem functional_formula (L : P →ₗ[ℝ] ℝ) (p : P) :
    L p=p.1*L (1,0)+p.2*L (0,1) := by
  have he : p=p.1 • ((1,0):P)+p.2 • ((0,1):P) := by apply Prod.ext <;> simp
  calc
    _ = L (p.1 • ((1,0):P)+p.2 • ((0,1):P)) := congrArg L he
    _ = _ := by rw [map_add,map_smul,map_smul]; rfl

/-- A nontrivial balanced functional on an original supporting edge
cannot be purely transverse. Normalizing the longitudinal coefficient
recovers the unique slope (and may reverse the upper/lower labels). -/
theorem functional_to_slope (C : Set P) (t : ℝ) (L : P →ₗ[ℝ] ℝ)
    (hside : ∀ z∈C, 0≤z.1) (h : functionalBalanced C (0,t) L) :
    ∃ k : ℝ, L (0,1)≠0 ∧ (∀ z, L z=L (0,1)*slopeRead k z) ∧ balancedSlope C t k := by
  obtain ⟨p,hp,q,hq,hlt,hbal,hbounds⟩ := h
  have hne : L (0,1)≠0 := by
    intro he
    have h₁ (z : P) : L z=z.1*L (1,0) := by rw [functional_formula,he]; ring
    rw [h₁ p,h₁ q,h₁ (0,t)] at hbal
    rw [h₁ q,h₁ p] at hlt
    change p.1*L (1,0)+q.1*L (1,0)=2*(0*L (1,0)) at hbal
    rcases le_total 0 (L (1,0)) with hle|hle
    · have hp' := mul_nonneg (hside p hp) hle
      have hq' := mul_nonneg (hside q hq) hle
      linarith
    · have hp' := mul_nonpos_of_nonneg_of_nonpos (hside p hp) hle
      have hq' := mul_nonpos_of_nonneg_of_nonpos (hside q hq) hle
      linarith
  let k := -(L (1,0))/L (0,1)
  have hr (z : P) : L z=L (0,1)*slopeRead k z := by
    rw [functional_formula]
    unfold slopeRead k
    field_simp [hne]
    ring
  have hbal' : slopeRead k p+slopeRead k q=2*t := by
    have hh := hbal
    rw [hr p,hr q,hr (0,t)] at hh
    have he : slopeRead k (0,t)=t := by simp [slopeRead]
    rw [he] at hh
    apply mul_left_cancel₀ hne
    linarith
  refine ⟨k,hne,hr,?_⟩
  rcases lt_or_gt_of_ne hne with hn|hp'
  · refine ⟨q,hq,p,hp,by linarith,?_⟩
    intro z hz
    have hh := hbounds z hz
    rw [hr q,hr z,hr p] at hh
    constructor
    · exact le_of_mul_le_mul_left (a:= -L (0,1)) (by linarith [hh.2]) (by linarith)
    · exact le_of_mul_le_mul_left (a:= -L (0,1)) (by linarith [hh.1]) (by linarith)
  · refine ⟨p,hp,q,hq,hbal',?_⟩
    intro z hz
    have hh := hbounds z hz
    rw [hr q,hr z,hr p] at hh
    exact ⟨le_of_mul_le_mul_left hh.1 hp',le_of_mul_le_mul_left hh.2 hp'⟩

theorem balanced_functionals_proportional (C : Set P) (hc : IsCompact C)
    (hv : Convex ℝ C) (hint : (interior C).Nonempty) (hconst : constantBoundary C)
    (hside : ∀ z∈C,0≤z.1)
    (hzero : ∀ z∈C,z.1=0→0≤z.2 ∧ z.2≤1)
    (hA : (0,0)∈C) (hB : (0,1)∈C)
    (t : ℝ) (L M : P →ₗ[ℝ] ℝ)
    (hL : functionalBalanced C (0,t) L) (hM : functionalBalanced C (0,t) M) :
    ∃ c : ℝ, c≠0 ∧ ∀ z, L z=c*M z := by
  obtain ⟨k,hk,hr,hbal⟩ := functional_to_slope C t L hside hL
  obtain ⟨l,hl,hr',hbal'⟩ := functional_to_slope C t M hside hM
  have he := balanced_slope_unique C hc hv hint hconst hside hzero hA hB t k l hbal hbal'
  refine ⟨L (0,1)/M (0,1),div_ne_zero hk hl,?_⟩
  intro z
  rw [hr z,hr' z,he]
  field_simp [hl]

/-- A balancing direction at an interior point of an original edge
has unique original supporting points. In particular it cannot be
the normal to any nondegenerate exposed edge. -/
theorem interior_balanced_unique_extrema (C : Set P) (hc : IsCompact C)
    (hv : Convex ℝ C) (hint : (interior C).Nonempty) (hconst : constantBoundary C)
    (hside : ∀ z∈C, 0≤z.1)
    (hzero : ∀ z∈C,z.1=0→0≤z.2 ∧ z.2≤1)
    (hA : (0,0)∈C) (hB : (0,1)∈C)
    (t : ℝ) (ht : 0<t) (ht' : t<1) (L : P →ₗ[ℝ] ℝ)
    (hL : functionalBalanced C (0,t) L) :
    ∃ p∈C, ∃ q∈C, ∀ z∈C,
      (L q≤L z ∧ L z≤L p) ∧ (L z=L p→z=p) ∧ (L z=L q→z=q) := by
  have hsh := constant_gives_center_shared C hc hv hint hconst hside hA hB
  obtain ⟨p,hp,q,hq,hp',hq',hs⟩ :=
    shared_support_pair C hv hside hzero hA hB hsh
  have hD : 0<spanHeight p q := add_pos hp' hq'
  let l := slopeNumerator t p q/spanHeight p q
  have hl : balancedSlope C t l := pair_balanced_slope C p q hp hq hD hs t ht.le ht'.le
  obtain ⟨k,hkn,hr,hk⟩ := functional_to_slope C t L hside hL
  have he := balanced_slope_unique C hc hv hint hconst hside hzero hA hB t k l hk hl
  have hre (z : P) : L z=L (0,1)*slopeRead l z := by rw [← he]; exact hr z
  have he' (z : P) : spanHeight p q*slopeRead l z=supportRead t p q z := by
    unfold slopeRead supportRead l
    have hd : spanHeight p q*(slopeNumerator t p q/spanHeight p q)=slopeNumerator t p q := by
      field_simp [ne_of_gt hD]
    calc
      _ = spanHeight p q*z.2-(spanHeight p q*(slopeNumerator t p q/spanHeight p q))*z.1 := by ring
      _ = _ := by rw [hd]
  have hvals := source_support_values p q t
  have hbnd (z : P) (hz : z∈C) : slopeRead l q≤slopeRead l z ∧ slopeRead l z≤slopeRead l p := by
    have h := pair_supports_all_parameters C p q hs t ht.le ht'.le z hz
    exact ⟨le_of_mul_le_mul_left (by rw [he',he',hvals.2]; exact h.1) hD,
      le_of_mul_le_mul_left (by rw [he',he',hvals.1]; exact h.2) hD⟩
  have huniq (z : P) (hz : z∈C) :
      (slopeRead l z=slopeRead l p → z=p) ∧ (slopeRead l z=slopeRead l q → z=q) := by
    have h := pair_interior_unique_support C p q hD hs t ht ht' z hz
    constructor
    · intro hz'
      apply h.1
      rw [← he',hz',he',hvals.1]
    · intro hz'
      apply h.2
      rw [← he',hz',he',hvals.2]
  have hEq (z w : P) (h : L z=L w) : slopeRead l z=slopeRead l w := by
    rw [hre z,hre w] at h
    exact mul_left_cancel₀ hkn h
  rcases lt_or_gt_of_ne hkn with hn|hpL
  · refine ⟨q,hq,p,hp,?_⟩
    intro z hz
    have hh := hbnd z hz
    have hu := huniq z hz
    refine ⟨⟨?_,?_⟩,fun h => hu.2 (hEq _ _ h),fun h => hu.1 (hEq _ _ h)⟩
    · rw [hre p,hre z]; exact mul_le_mul_of_nonpos_left hh.2 hn.le
    · rw [hre z,hre q]; exact mul_le_mul_of_nonpos_left hh.1 hn.le
  · refine ⟨p,hp,q,hq,?_⟩
    intro z hz
    have hh := hbnd z hz
    have hu := huniq z hz
    refine ⟨⟨?_,?_⟩,fun h => hu.1 (hEq _ _ h),fun h => hu.2 (hEq _ _ h)⟩
    · rw [hre q,hre z]; exact mul_le_mul_of_nonneg_left hh.1 hpL.le
    · rw [hre z,hre p]; exact mul_le_mul_of_nonneg_left hh.2 hpL.le

/-- Translate an original functional along an invertible affine chart;
only a common additive offset disappears. -/
def transportedFunctional (f : P ≃ᵃ[ℝ] P) (L : P →ₗ[ℝ] ℝ) : P →ₗ[ℝ] ℝ :=
  L.comp f.symm.linear.toLinearMap

theorem transported_read (f : P ≃ᵃ[ℝ] P) (L : P →ₗ[ℝ] ℝ) (z : P) :
    transportedFunctional f L (f z)=L z-L (f.symm 0) := by
  have h := affine_formula f.symm (f z)
  rw [AffineEquiv.symm_apply_apply] at h
  have h' := congrArg L h
  rw [map_add] at h'
  change L (f.symm.linear (f z))=_
  linarith

theorem functionalBalanced_image (C : Set P) (f : P ≃ᵃ[ℝ] P)
    (x : P) (L : P →ₗ[ℝ] ℝ) (h : functionalBalanced C x L) :
    functionalBalanced (f '' C) (f x) (transportedFunctional f L) := by
  obtain ⟨p,hp,q,hq,hlt,he,hbounds⟩ := h
  refine ⟨f p,⟨p,hp,rfl⟩,f q,⟨q,hq,rfl⟩,?_,?_,?_⟩
  · rw [transported_read,transported_read]; linarith
  · rw [transported_read,transported_read,transported_read]; linarith
  · rintro _ ⟨z,hz,rfl⟩
    have h := hbounds z hz
    constructor <;> rw [transported_read,transported_read] <;> linarith [h.1,h.2]

def FullEdgeChart (C : Set P) (a b : P) (f : P ≃ᵃ[ℝ] P) : Prop :=
  f a=(0,0) ∧ f b=(0,1) ∧ a∈C ∧ b∈C ∧
    (∀ z∈f '' C, 0≤z.1) ∧
      (∀ z∈f '' C,z.1=0→0≤z.2 ∧ z.2≤1)

theorem edge_chart_anchor (f : P ≃ᵃ[ℝ] P) (a b : P) (t : ℝ)
    (ha : f a=(0,0)) (hb : f b=(0,1)) :
    f ((1-t) • a+t • b)=(0,t) := by
  have h := affine_formula f ((1-t) • a+t • b)
  have hlin : f.linear ((1-t) • a+t • b)=(1-t) • f.linear a+t • f.linear b := by
    rw [map_add,map_smul,map_smul]
  have h1 := affine_formula f a
  have h2 := affine_formula f b
  rw [ha] at h1
  rw [hb] at h2
  have ha' : f.linear a=(0,0)-f 0 := by rw [h1]; abel
  have hb' : f.linear b=(0,1)-f 0 := by rw [h2]; abel
  rw [h,hlin,ha',hb']
  apply Prod.ext <;> simp [smul_eq_mul] <;> ring

/-- On the original supporting edge, balancing directions at any
anchor differ only by a nonzero scalar. -/
theorem original_balanced_proportional (C : Set P) (hc : IsCompact C) (hv : Convex ℝ C)
    (hint : (interior C).Nonempty) (hconst : constantBoundary C)
    (a b : P) (f : P ≃ᵃ[ℝ] P) (hf : FullEdgeChart C a b f)
    (t : ℝ) (L M : P →ₗ[ℝ] ℝ)
    (hL : functionalBalanced C ((1-t) • a+t • b) L)
    (hM : functionalBalanced C ((1-t) • a+t • b) M) :
    ∃ c : ℝ, c≠0 ∧ ∀ z, L z=c*M z := by
  obtain ⟨hfa,hfb,ha,hb,hs,hzero⟩ := hf
  let D := f '' C
  have hd : IsCompact D := hc.image (affine_continuous f)
  have hdv : Convex ℝ D := hv.affine_image f.toAffineMap
  have hdi : (interior D).Nonempty := by
    change (interior ((affineHomeo f) '' C)).Nonempty
    rw [← (affineHomeo f).image_interior]
    exact hint.image _
  have ha' : (0,0)∈D := ⟨a,ha,hfa⟩
  have hb' : (0,1)∈D := ⟨b,hb,hfb⟩
  have hL' := functionalBalanced_image C f _ L hL
  have hM' := functionalBalanced_image C f _ M hM
  rw [edge_chart_anchor f a b t hfa hfb] at hL' hM'
  obtain ⟨c,hc',hread⟩ := balanced_functionals_proportional D hd hdv hdi
    (constantBoundary_image C f hconst) hs hzero ha' hb' t _ _ hL' hM'
  refine ⟨c,hc',?_⟩
  intro z
  have hz := hread (f z)
  have h0 := hread (f 0)
  rw [transported_read,transported_read] at hz h0
  simp only [map_zero,zero_sub] at h0
  linarith

/-- No balanced line with two distinct original lower supporting
vertices can cross the relative interior of another original edge.
This is the direction-transition obstruction, not a finite sample. -/
theorem original_interior_min_unique (C : Set P) (hc : IsCompact C) (hv : Convex ℝ C)
    (hint : (interior C).Nonempty) (hconst : constantBoundary C)
    (a b : P) (f : P ≃ᵃ[ℝ] P) (hf : FullEdgeChart C a b f)
    (t : ℝ) (ht : 0<t) (ht' : t<1) (L : P →ₗ[ℝ] ℝ)
    (hL : functionalBalanced C ((1-t) • a+t • b) L)
    (r s : P) (hr : r∈C) (hs : s∈C)
    (hminR : ∀ z∈C,L r≤L z) (hminS : ∀ z∈C,L s≤L z) : r=s := by
  obtain ⟨hfa,hfb,ha,hb,hside,hzero⟩ := hf
  let D := f '' C
  have hd : IsCompact D := hc.image (affine_continuous f)
  have hdv : Convex ℝ D := hv.affine_image f.toAffineMap
  have hdi : (interior D).Nonempty := by
    change (interior ((affineHomeo f) '' C)).Nonempty
    rw [← (affineHomeo f).image_interior]
    exact hint.image _
  have hL' := functionalBalanced_image C f _ L hL
  rw [edge_chart_anchor f a b t hfa hfb] at hL'
  obtain ⟨p,hp,q,hq,hbounds⟩ := interior_balanced_unique_extrema D hd hdv hdi
    (constantBoundary_image C f hconst) hside hzero ⟨a,ha,hfa⟩ ⟨b,hb,hfb⟩ t ht ht' _ hL'
  have hfr : f r∈D := ⟨r,hr,rfl⟩
  have hfs : f s∈D := ⟨s,hs,rfl⟩
  obtain ⟨q',hq',heq⟩ := hq
  -- hq was recovered directly in the actual image carrier.
  have hR := hminR q' hq'
  have hS := hminS q' hq'
  have hQr := (hbounds (f r) hfr).1.1
  have hQs := (hbounds (f s) hfs).1.1
  rw [← heq,transported_read,transported_read] at hQr hQs
  have hreadR : transportedFunctional f L (f r)=transportedFunctional f L q := by
    rw [← heq,transported_read,transported_read]; linarith
  have hreadS : transportedFunctional f L (f s)=transportedFunctional f L q := by
    rw [← heq,transported_read,transported_read]; linarith
  exact f.injective (((hbounds (f r) hfr).2.2 hreadR).trans ((hbounds (f s) hfs).2.2 hreadS).symm)

#print axioms two_balanced_slopes_strip
#print axioms balanced_slope_unique
#print axioms pair_balanced_slope
#print axioms pair_interior_unique_support
#print axioms functional_formula
#print axioms functional_to_slope
#print axioms balanced_functionals_proportional
#print axioms interior_balanced_unique_extrema
#print axioms transported_read
#print axioms functionalBalanced_image
#print axioms edge_chart_anchor
#print axioms original_balanced_proportional
#print axioms original_interior_min_unique
end PolygonBalancedDirections
