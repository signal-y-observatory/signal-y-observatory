import PolygonMidlineAntipodes
import PolygonSupportVelocity

open Set MeasureTheory
open scoped ENNReal
namespace PolygonAntipodalSupport
open ReflectedAreaConvexity ReflectedAreaEquality SharedEdgeVertexPair QuadrilateralEdgeStrip
open PentagonPairRestriction HexagonOppositePairs PolygonBalancedDirections PolygonOddDirections
open PolygonDirectionCount PolygonCyclicPairing PolygonMidlineCrossing PolygonBalancedVertexCount
open PolygonMidlineAntipodes PolygonSupportVelocity

variable {n : ℕ}

def halfShift (n : ℕ) : Fin (n+3) := Fin.ofNat (n+3) ((n+3)/2)

theorem halfShift_ne_zero (n : ℕ) : halfShift n≠0 := by
  intro h
  have he := congrArg Fin.val h
  change ((n+3)/2)%(n+3)=0 at he
  rw [Nat.mod_eq_of_lt (by omega)] at he
  omega

/-- The unique support maximum reverses to the unique minimum exactly
halfway around the original cycle. The two incident edge increments
reverse signs under the opposite-edge pairing. -/
theorem support_extrema_antipodal (v : Fin (n+3) → P) (hs : strictSides v)
    (hedge : ∀ i,edgeSide (convexHull ℝ (Set.range v)) (v i) (v (i+1)))
    (hpar : ∀ i, Parallel v i (i+halfShift n))
    (L : P →ₗ[ℝ] ℝ) (j k : Fin (n+3))
    (hmax : ∀ l, L (v l)≤L (v j) ∧ (L (v l)=L (v j)→v l=v j))
    (hmin : ∀ l, L (v k)≤L (v l) ∧ (L (v l)=L (v k)→v l=v k)) :
    k=j+halfShift n := by
  let b := j-1
  have hb : b+1=j := by unfold b; exact sub_add_cancel j 1
  have ha : 0<L (edgeVector v b) := by
    change 0<L (v (b+1)-v b)
    rw [hb,map_sub]
    apply sub_pos.mpr
    have h := hmax b
    refine lt_of_le_of_ne h.1 ?_
    intro he
    have hf := (hedge b).2.2.1
    rw [hb] at hf
    exact hf (h.2 he)
  have hc : L (edgeVector v j)<0 := by
    change L (v (j+1)-v j)<0
    rw [map_sub]
    apply sub_neg.mpr
    have h := hmax (j+1)
    refine lt_of_le_of_ne h.1 ?_
    intro he
    exact (hedge j).2.2.1 (h.2 he).symm
  have hne (x : Fin (n+3)) : x≠x+halfShift n := by
    intro h
    exact halfShift_ne_zero n (add_left_cancel (h.symm.trans (add_zero x).symm))
  obtain ⟨r,hr,her⟩ := parallel_negative v hs hedge b (b+halfShift n) (hne b) (hpar b)
  obtain ⟨t,ht,het⟩ := parallel_negative v hs hedge j (j+halfShift n) (hne j) (hpar j)
  have hnext : b+halfShift n+1=j+halfShift n := by rw [← hb]; abel
  have hneg : 0<(-L) (edgeVector v (b+halfShift n)) := by
    rw [her,LinearMap.neg_apply,map_smul]; change 0 < -(r*L (edgeVector v b))
    exact neg_pos.mpr (mul_neg_of_neg_of_pos hr ha)
  have hpos : (-L) (edgeVector v (b+halfShift n+1))<0 := by
    rw [hnext,het,LinearMap.neg_apply,map_smul]; change -(t*L (edgeVector v j))<0
    exact neg_neg_of_pos (mul_pos_of_neg_of_neg ht hc)
  have hglobal := local_max_global v hs (-L) (b+halfShift n) hneg hpos k
  rw [hnext,LinearMap.neg_apply,LinearMap.neg_apply] at hglobal
  have he : L (v (j+halfShift n))=L (v k) := le_antisymm (by linarith) (hmin _).1
  exact (vertex_injective v hs hedge ((hmin _).2 he)).symm

/-- A support reading is a linear functional before the common
affine-chart offset is removed. -/
def supportFunctional (t : ℝ) (p q : P) : P →ₗ[ℝ] ℝ where
  toFun z := supportRead t p q z
  map_add' a b := by unfold supportRead; simp; ring
  map_smul' c z := by unfold supportRead; simp [smul_eq_mul]; ring

def originalSupport (f : P ≃ᵃ[ℝ] P) (t : ℝ) (p q : P) : P →ₗ[ℝ] ℝ :=
  (supportFunctional t p q).comp f.linear.toLinearMap

theorem original_support_read (f : P ≃ᵃ[ℝ] P) (t : ℝ) (p q z : P) :
    originalSupport f t p q z=supportRead t p q (f z)-supportRead t p q (f 0) := by
  have h := congrArg (supportFunctional t p q) (affine_formula f z)
  rw [map_add] at h
  change supportRead t p q (f z)=originalSupport f t p q z+supportRead t p q (f 0) at h
  linarith

/-- Extract an exact same-height pair of ORIGINAL vertices, in the
edge chart of an actual supporting side. All original hull and
frontier hypotheses are retained. -/
theorem original_equal_height_pair (v : Fin (n+3) → P) (C : Set P)
    (hC : C=convexHull ℝ (Set.range v)) (hc : IsCompact C) (hint : (interior C).Nonempty)
    (hs : strictSides v) (hedge : ∀ i,edgeSide C (v i) (v (i+1)))
    (hconst : constantBoundary C) (i : Fin (n+3)) :
    ∃ f : P ≃ᵃ[ℝ] P, FullEdgeChart C (v i) (v (i+1)) f ∧
      ∃ j k : Fin (n+3), j≠k ∧ 0<(f (v j)).1 ∧ 0<(f (v k)).1 ∧
        (f (v j)).1=(f (v k)).1 ∧ pairSupports (f '' C) (f (v j)) (f (v k)) := by
  obtain ⟨f,hf⟩ := strict_edge_chart v C hC hs hedge i
  let D := f '' C
  let V := Set.range (fun j=>f (v j))
  have hD : D=convexHull ℝ V := by
    change f.toAffineMap '' C=_
    rw [hC,AffineMap.image_convexHull]
    exact congrArg (convexHull ℝ) (range_comp' f v).symm
  have hd : IsCompact D := hc.image (affine_continuous f)
  have hdv : Convex ℝ D := hD ▸ convex_convexHull _ _
  have hdi : (interior D).Nonempty := by
    change (interior ((affineHomeo f) '' C)).Nonempty
    rw [← (affineHomeo f).image_interior]
    exact hint.image _
  have hconstD := constantBoundary_image C f hconst
  have hA : (0,0)∈D := ⟨v i,hf.2.2.1,hf.1⟩
  have hB : (0,1)∈D := ⟨v (i+1),hf.2.2.2.1,hf.2.1⟩
  have hside := hf.2.2.2.2.1
  have hzero := hf.2.2.2.2.2
  have hfront (x : ℝ) (hx : (0,x)∈D) : (0,x)∈frontier D := by
    have hsub : D⊆Ici (0:ℝ) ×ˢ (univ:Set ℝ) := fun p hp => ⟨hside p hp,mem_univ _⟩
    rw [frontier,hd.isClosed.closure_eq]
    refine ⟨hx,?_⟩
    intro h
    have hh := interior_mono hsub h
    rw [interior_prod_eq,interior_Ici] at hh
    exact (lt_irrefl (0:ℝ)) hh.1
  have hM : (0,1/2)∈D := by
    have h := hdv hA hB (show (0:ℝ)≤1/2 by norm_num) (show (0:ℝ)≤1/2 by norm_num)
      (show (1/2:ℝ)+1/2=1 by norm_num)
    have hh : (1/2:ℝ) • ((0,0):P)+(1/2:ℝ) • ((0,1):P)=(0,1/2) := by norm_num
    rwa [hh] at h
  obtain ⟨r,hr⟩ := hconstD
  have he (t : ℝ) : reflectedHull D 0 t=hullAt D (0,t) := by simp [reflectedHull,hullAt,horizontalAnchor]
  have harea : volume (reflectedHull D 0 0)=volume (reflectedHull D 0 1) := by
    rw [he,he,hr _ (hfront _ hA),hr _ (hfront _ hB)]
  have hmid : volume (reflectedHull D 0 (1/2))=
      ENNReal.ofReal (1/2)*volume (reflectedHull D 0 0)+
      ENNReal.ofReal (1/2)*volume (reflectedHull D 0 1) := by
    rw [he,he,he,hr _ (hfront _ hM),hr _ (hfront _ hA),hr _ (hfront _ hB),← add_mul]
    have hsum : ENNReal.ofReal (1/2)+ENNReal.ofReal (1/2)=1 := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    rw [hsum,one_mul]
  have hsh := (reflected_midpoint_iff_shared_all D 0 hd hdv hdi).mp hmid
  obtain ⟨p,⟨j,rfl⟩,q,⟨k,rfl⟩,hneq,hp,hq,hpair⟩ :=
    (polygon_center_vertex_test V D hD hside hzero hA hB).mp (hsh 0)
  have hpairD : pairSupports D (f (v j)) (f (v k)) := hD.symm ▸
    (pair_supports_hull_iff V (f (v j)) (f (v k))).mpr hpair
  have hmem (j : Fin (n+3)) : f (v j)∈D := hD.symm ▸ subset_convexHull ℝ _ ⟨j,rfl⟩
  have heq := equal_area_equal_height D hd hdv _ _ (hmem j) (hmem k) hp hq hside hpairD hsh harea
  exact ⟨f,hf,j,k,fun h=>hneq (by rw [h]),hp,hq,heq,hpairD⟩

/-- The equal-height pair is exactly antipodal in the original
cycle, because its midpoint parameter gives unique upper/lower extrema. -/
theorem recovered_pair_antipodal (v : Fin (n+3) → P) (C : Set P)
    (hC : C=convexHull ℝ (Set.range v)) (hs : strictSides v)
    (hedge : ∀ i,edgeSide C (v i) (v (i+1))) (hpar : ∀ i, Parallel v i (i+halfShift n))
    (f : P ≃ᵃ[ℝ] P) (j k : Fin (n+3))
    (hp : 0<(f (v j)).1) (hq : 0<(f (v k)).1)
    (hpair : pairSupports (f '' C) (f (v j)) (f (v k))) :
    k=j+halfShift n := by
  let p := f (v j)
  let q := f (v k)
  let L := originalSupport f (1/2) p q
  have hD : 0<spanHeight p q := add_pos hp hq
  have hmem (l : Fin (n+3)) : f (v l)∈f '' C :=
    ⟨v l,hC.symm ▸ subset_convexHull ℝ _ ⟨l,rfl⟩,rfl⟩
  have hvals := source_support_values p q (1/2)
  have hmax (l : Fin (n+3)) : L (v l)≤L (v j) ∧ (L (v l)=L (v j)→v l=v j) := by
    have hb := pair_supports_all_parameters _ p q hpair (1/2) (by norm_num) (by norm_num) _ (hmem l)
    have hu := pair_interior_unique_support _ p q hD hpair (1/2) (by norm_num) (by norm_num) _ (hmem l)
    constructor
    · unfold L; rw [original_support_read,original_support_read]
      change _≤supportRead (1/2) p q p-supportRead (1/2) p q (f 0)
      rw [hvals.1]; linarith [hb.2]
    · intro he
      unfold L at he
      rw [original_support_read,original_support_read] at he
      apply f.injective
      apply hu.1
      change supportRead (1/2) p q (f (v l))-supportRead (1/2) p q (f 0)=
        supportRead (1/2) p q p-supportRead (1/2) p q (f 0) at he
      linarith [hvals.1]
  have hmin (l : Fin (n+3)) : L (v k)≤L (v l) ∧ (L (v l)=L (v k)→v l=v k) := by
    have hb := pair_supports_all_parameters _ p q hpair (1/2) (by norm_num) (by norm_num) _ (hmem l)
    have hu := pair_interior_unique_support _ p q hD hpair (1/2) (by norm_num) (by norm_num) _ (hmem l)
    constructor
    · unfold L; rw [original_support_read,original_support_read]
      change supportRead (1/2) p q q-supportRead (1/2) p q (f 0)≤_
      rw [hvals.2]; linarith [hb.1]
    · intro he
      unfold L at he
      rw [original_support_read,original_support_read] at he
      apply f.injective
      apply hu.2
      change supportRead (1/2) p q (f (v l))-supportRead (1/2) p q (f 0)=
        supportRead (1/2) p q q-supportRead (1/2) p q (f 0) at he
      linarith [hvals.2]
  exact support_extrema_antipodal v hs (hC ▸ hedge) hpar L j k hmax hmin

#print axioms halfShift_ne_zero
#print axioms support_extrema_antipodal
#print axioms original_support_read
#print axioms original_equal_height_pair
#print axioms recovered_pair_antipodal

/-- Each original vertex has an edge-normal midline which also
contains its exact antipodal vertex. -/
theorem vertex_midline_partner (v : Fin (n+3) → P) (C : Set P)
    (hC : C=convexHull ℝ (Set.range v)) (hc : IsCompact C) (hint : (interior C).Nonempty)
    (hs : strictSides v) (hedge : ∀ i,edgeSide C (v i) (v (i+1)))
    (hconst : constantBoundary C) (j : Fin (n+3)) :
    ∃ d, readLevel v d j=0 ∧ readLevel v d (j+halfShift n)=0 := by
  classical
  have hcount := strict_polygon_exact_midlines v C hC hc hint hs hedge hconst
  let S := Finset.univ.filter (fun d=>readLevel v d j=0)
  have hS : S.card=2 := hcount.2 j
  obtain ⟨d,hd⟩ := Finset.card_pos.mp (show 0<S.card by omega)
  have hj := (Finset.mem_filter.mp hd).2
  let R := Finset.univ.filter (fun l=>readLevel v d l=0)
  have hR : R.card=2 := hcount.1 d
  have hlt : ({j}:Finset (Fin (n+3))).card<R.card := by simp [hR]
  obtain ⟨l,hl,hlj⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hlne : j≠l := by simpa [ne_comm] using hlj
  have hlz := (Finset.mem_filter.mp hl).2
  have he := strict_polygon_midline_antipodes v C hC hc hint hs hedge hconst d j l hlne hj hlz
  exact ⟨d,hj,by change readLevel v d (j+Fin.ofNat (n+3) ((n+3)/2))=0; rw [← he]; exact hlz⟩

/-- Equal transverse coordinates in the edge chart mean equality
of the original edge-normal readings. -/
theorem chart_height_normal_eq (v : Fin (n+3) → P) (C : Set P) (i j k : Fin (n+3))
    (f : P ≃ᵃ[ℝ] P) (hf : FullEdgeChart C (v i) (v (i+1)) f)
    (he : (f (v j)).1=(f (v k)).1) : normal v i (v j)=normal v i (v k) := by
  have h₁ := tri_affine f (v i) (v (i+1)) (v j)
  have h₂ := tri_affine f (v i) (v (i+1)) (v k)
  rw [hf.1,hf.2.1] at h₁ h₂
  have h₁' : -(f (v j)).1=triFactor f*tri (v i) (v (i+1)) (v j) := by simpa [tri,det2] using h₁
  have h₂' : -(f (v k)).1=triFactor f*tri (v i) (v (i+1)) (v k) := by simpa [tri,det2] using h₂
  have hT : tri (v i) (v (i+1)) (v j)=tri (v i) (v (i+1)) (v k) :=
    mul_left_cancel₀ (triFactor_ne_zero f) (by linarith)
  linarith [normal_diff v i j,normal_diff v i k]

/-- The antipodal support chord lies on the actual halfway line of
its parallel original edge: every antipodal vertex pair is already
accounted for by the exact midline inventory. -/
theorem recovered_pair_on_midline (v : Fin (n+3) → P) (C : Set P)
    (hC : C=convexHull ℝ (Set.range v)) (hc : IsCompact C) (hint : (interior C).Nonempty)
    (hs : strictSides v) (hedge : ∀ i,edgeSide C (v i) (v (i+1)))
    (hconst : constantBoundary C) (i j k : Fin (n+3))
    (hjk : j≠k) (hanti : k=j+halfShift n)
    (hn : normal v i (v j)=normal v i (v k)) :
    readLevel v i j=0 ∧ readLevel v i k=0 := by
  have hedge' : ∀ i,edgeSide (convexHull ℝ (Set.range v)) (v i) (v (i+1)) := hC ▸ hedge
  obtain ⟨d,hj,hk⟩ := vertex_midline_partner v C hC hc hint hs hedge hconst j
  rw [← hanti] at hk
  have hdn : normal v d (v j)=normal v d (v k) := (sub_eq_zero.mp hj).trans (sub_eq_zero.mp hk).symm
  let w := v j-v k
  have hw : w≠0 := fun he=>hjk (vertex_injective v hs hedge' (sub_eq_zero.mp he))
  have hdeti : det2 (edgeVector v i) w=0 := by
    change normal v i (v j-v k)=0
    rw [map_sub,hn,sub_self]
  have hdetd : det2 (edgeVector v d) w=0 := by
    change normal v d (v j-v k)=0
    rw [map_sub,hdn,sub_self]
  have he₁ : det2 w (edgeVector v i)=0 := by rw [det_antisymm,hdeti,neg_zero]
  have he₂ : det2 w (edgeVector v d)=0 := by rw [det_antisymm,hdetd,neg_zero]
  obtain ⟨r,hr⟩ := det_zero_scalar _ _ hw he₁
  obtain ⟨t,ht⟩ := det_zero_scalar _ _ hw he₂
  have hpar : Parallel v i d := by
    unfold Parallel; rw [hr,ht]; unfold det2; simp [smul_eq_mul]; ring
  exact ⟨(parallel_same_midline v hs hedge' i d j hpar).mpr hj,
    (parallel_same_midline v hs hedge' i d k hpar).mpr hk⟩

/-- The antipodal edge starts and ends have the opposite extreme
reading in the corresponding support direction. -/
theorem opposite_edge_readings (v : Fin (n+3) → P) (hs : strictSides v)
    (hedge : ∀ i,edgeSide (convexHull ℝ (Set.range v)) (v i) (v (i+1)))
    (hpar : ∀ i, Parallel v i (i+halfShift n)) (i : Fin (n+3)) :
    normal v i (v i)+normal v i (v (i+halfShift n))=2*midLevel v i ∧
    normal v i (v (i+1))+normal v i (v (i+1+halfShift n))=2*midLevel v i := by
  have hne : i≠i+halfShift n := fun h=>halfShift_ne_zero n (add_left_cancel (h.symm.trans (add_zero i).symm))
  have hhigh : high v i=normal v i (v (i+halfShift n)) := by
    apply le_antisymm
    · exact (opposite_high_face v hs hedge i (i+halfShift n) hne (hpar i) (topSite v i)).1
    · exact (original_normal_bounds v hs i (i+halfShift n)).2
  have hnext : normal v i (v (i+1+halfShift n))=normal v i (v (i+halfShift n)) := by
    rw [show i+1+halfShift n=i+halfShift n+1 by abel]
    exact (opposite_high_face v hs hedge i (i+halfShift n) hne (hpar i) _).2.mpr (Or.inr rfl)
  constructor
  · unfold midLevel low; rw [hhigh]; ring
  · rw [normal_edge_eq,hnext]
    unfold midLevel low; rw [hhigh]; ring

/-- At either endpoint, two independent exact readings force the
sum of that endpoint and its antipode to be the common recovered
support-pair sum. -/
theorem endpoint_pair_sum (v : Fin (n+3) → P) (C : Set P)
    (hC : C=convexHull ℝ (Set.range v)) (hc : IsCompact C) (hint : (interior C).Nonempty)
    (hs : strictSides v) (hedge : ∀ i,edgeSide C (v i) (v (i+1)))
    (hconst : constantBoundary C) (i j k a : Fin (n+3))
    (f : P ≃ᵃ[ℝ] P) (hf : FullEdgeChart C (v i) (v (i+1)) f)
    (hp : 0<(f (v j)).1) (hq : 0<(f (v k)).1)
    (hpair : pairSupports (f '' C) (f (v j)) (f (v k)))
    (hmj : readLevel v i j=0) (hmk : readLevel v i k=0)
    (t : ℝ) (ht : 0≤t) (ht₁ : t≤1)
    (ha : v a=(1-t) • v i+t • v (i+1))
    (hOpp : normal v i (v a)+normal v i (v (a+halfShift n))=2*midLevel v i) :
    v a+v (a+halfShift n)=v j+v k := by
  let p := f (v j)
  let q := f (v k)
  let L := originalSupport f t p q
  have hD : 0<spanHeight p q := add_pos hp hq
  have hv : Convex ℝ C := by rw [hC]; exact convex_convexHull _ _
  have hmem (l : Fin (n+3)) : v l∈C := hC.symm ▸ subset_convexHull ℝ _ ⟨l,rfl⟩
  have hfa : f (v a)=(0,t) := by rw [ha,edge_chart_anchor f _ _ t hf.1 hf.2.1]
  have hvals := source_support_values p q t
  have hLsum : L (v j)+L (v k)=2*L (v a) := by
    unfold L
    rw [original_support_read,original_support_read,original_support_read,hfa]
    change supportRead t p q p-supportRead t p q (f 0)+
      (supportRead t p q q-supportRead t p q (f 0))=2*(supportRead t p q (0,t)-supportRead t p q (f 0))
    rw [hvals.1,hvals.2]
    unfold supportRead; simp; ring
  have hLB (z : P) (hz : z∈C) : L (v k)≤L z ∧ L z≤L (v j) := by
    have hb := pair_supports_all_parameters _ p q hpair t ht ht₁ (f z) ⟨z,hz,rfl⟩
    unfold L
    rw [original_support_read,original_support_read,original_support_read]
    change supportRead t p q q-supportRead t p q (f 0)≤supportRead t p q (f z)-supportRead t p q (f 0) ∧
      supportRead t p q (f z)-supportRead t p q (f 0)≤supportRead t p q p-supportRead t p q (f 0)
    rw [hvals.1,hvals.2]
    exact ⟨by linarith [hb.1],by linarith [hb.2]⟩
  have hLe : L (edgeVector v i)=spanHeight p q := by
    change L (v (i+1)-v i)=_
    unfold L
    rw [map_sub,original_support_read,original_support_read,hf.1,hf.2.1]
    unfold supportRead; simp; ring
  have hLt : L (v k)<L (v j) := by
    have h₁ := (hLB (v i) (hmem i)).1
    have h₂ := (hLB (v (i+1)) (hmem (i+1))).2
    have h := hLe
    change L (v (i+1)-v i)=_ at h
    rw [map_sub] at h
    linarith
  have hL : functionalBalanced C (v a) L :=
    ⟨v j,hmem j,v k,hmem k,hLt,hLsum,hLB⟩
  obtain ⟨d,hd₁,hd₂⟩ := vertex_midline_partner v C hC hc hint hs hedge hconst a
  have hNd := normal_balanced_at_level v C hC hs d (v a) (sub_eq_zero.mp hd₁)
  rw [ha] at hL hNd
  obtain ⟨r,hr,hprop⟩ := original_balanced_proportional C hc hv hint hconst (v i) (v (i+1)) f hf t L (normal v d) hL hNd
  have hLa : L (v (a+halfShift n))=L (v a) := by
    rw [hprop,hprop,sub_eq_zero.mp hd₁,sub_eq_zero.mp hd₂]
  let w := v a+v (a+halfShift n)-(v j+v k)
  have hLw : L w=0 := by unfold w; rw [map_sub,map_add,map_add,hLa]; linarith
  have hNw : normal v i w=0 := by
    unfold w; rw [map_sub,map_add,map_add,sub_eq_zero.mp hmj,sub_eq_zero.mp hmk]; linarith
  have hdet : det2 (edgeVector v i) w=0 := hNw
  obtain ⟨c,hcw⟩ := det_zero_scalar _ _ (edgeVector_ne_zero v (hC ▸ hedge) i) hdet
  rw [hcw,map_smul,hLe,smul_eq_mul] at hLw
  have hcz : c=0 := (mul_eq_zero.mp hLw).resolve_right (ne_of_gt hD)
  rw [hcz,zero_smul] at hcw
  exact sub_eq_zero.mp hcw

/-- Whole-boundary constancy for a strictly convex polygon forces
equal reversed opposite displacements, and hence central symmetry
of the unchanged original hull. -/
theorem strict_polygon_constant_symmetric (v : Fin (n+3) → P) (C : Set P)
    (hC : C=convexHull ℝ (Set.range v)) (hc : IsCompact C) (hint : (interior C).Nonempty)
    (hs : strictSides v) (hedge : ∀ i,edgeSide C (v i) (v (i+1)))
    (hconst : constantBoundary C) :
    (mirror (mid (v 0) (v (halfShift n)))) '' C=C := by
  have hpar : ∀ i, Parallel v i (i+halfShift n) :=
    strict_polygon_cyclic_partner v C hC hc hint hs hedge hconst
  have hedge' : ∀ i,edgeSide (convexHull ℝ (Set.range v)) (v i) (v (i+1)) := hC ▸ hedge
  have hdisp (i : Fin (n+3)) : v (i+halfShift n+1)-v (i+halfShift n)= -(v (i+1)-v i) := by
    obtain ⟨f,hf,j,k,hjk,hp,hq,he,hpair⟩ := original_equal_height_pair v C hC hc hint hs hedge hconst i
    have hanti := recovered_pair_antipodal v C hC hs hedge hpar f j k hp hq hpair
    have hn := chart_height_normal_eq v C i j k f hf he
    obtain ⟨hmj,hmk⟩ := recovered_pair_on_midline v C hC hc hint hs hedge hconst i j k hjk hanti hn
    have hOpp := opposite_edge_readings v hs hedge' hpar i
    have ha := endpoint_pair_sum v C hC hc hint hs hedge hconst i j k i f hf hp hq hpair hmj hmk
      0 (by norm_num) (by norm_num) (by simp) hOpp.1
    have hb := endpoint_pair_sum v C hC hc hint hs hedge hconst i j k (i+1) f hf hp hq hpair hmj hmk
      1 (by norm_num) (by norm_num) (by simp) hOpp.2
    rw [show i+halfShift n+1=i+1+halfShift n by abel]
    have heq := ha.trans hb.symm
    have heq' := congrArg (fun x : P=>x-v (i+1)-v (i+halfShift n)) heq
    abel_nf at heq' ⊢
    exact heq'.symm
  exact opposite_displacement_hull v (halfShift n) C hC hdisp

#print axioms vertex_midline_partner
#print axioms chart_height_normal_eq
#print axioms recovered_pair_on_midline
#print axioms opposite_edge_readings
#print axioms endpoint_pair_sum
#print axioms strict_polygon_constant_symmetric

end PolygonAntipodalSupport
