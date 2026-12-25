import EllipsoidHexagonJoin
import Mathlib.Analysis.LocallyConvex.Separation

open Set MeasureTheory
open scoped Pointwise ENNReal
noncomputable section
namespace EllipsoidBoundary.Support

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A directional support reading, with the actual point set retained. -/
def support (K : Set V) (l : V →L[ℝ] ℝ) : ℝ := sSup (l '' K)

theorem support_spec {K : Set V} (hc : IsCompact K) (hne : K.Nonempty)
    (l : V →L[ℝ] ℝ) : IsGreatest (l '' K) (support K l) :=
  (hc.image l.continuous).isGreatest_sSup (hne.image l)

theorem support_le {K : Set V} (hc : IsCompact K) (hne : K.Nonempty)
    (l : V →L[ℝ] ℝ) {x : V} (hx : x ∈ K) : l x ≤ support K l :=
  (support_spec hc hne l).2 ⟨x,hx,rfl⟩

/-- Translate the reflected hull to its moving center. -/
def centeredHull (K : Set V) (x : V) : Set V :=
  convexHull ℝ (((fun y => y - x) '' K) ∪ ((fun y => x - y) '' K))

theorem centered_hull_exact (K : Set V) (x : V) :
    (fun y => y - x) '' convexHull ℝ (K ∪ (fun y => (2 : ℝ) • x - y) '' K) =
    centeredHull K x := by
  let A : V →ᵃ[ℝ] V := (AffineEquiv.constVAdd ℝ V (-x)).toAffineMap
  have hA : (⇑A : V → V) = fun y => y - x := by
    funext y
    change -x + y = y - x
    abel_nf
  rw [← hA, A.image_convexHull, hA, Set.image_union, Set.image_image]
  unfold centeredHull
  congr 2
  funext y
  rw [two_smul]
  abel_nf

/-- The maximum support over the two opposite pieces is attained on
one actual original point; taking the convex hull cannot enlarge it. -/
theorem centered_support_witness {K : Set V} (hc : IsCompact K) (hne : K.Nonempty)
    (l : V →L[ℝ] ℝ) (x : V) :
    IsGreatest (l '' centeredHull K x)
      (max (support K l - l x) (support K (-l) + l x)) := by
  let a := support K l - l x
  let b := support K (-l) + l x
  have ha := support_spec hc hne l
  have hb := support_spec hc hne (-l)
  obtain ⟨p,hp,hp'⟩ := ha.1
  obtain ⟨q,hq,hq'⟩ := hb.1
  have hsub : ((fun y => y-x) '' K) ∪ ((fun y => x-y) '' K) ⊆ {z | l z ≤ max a b} := by
    rintro _ (⟨y,hy,rfl⟩ | ⟨y,hy,rfl⟩)
    · change l (y-x) ≤ max a b
      rw [map_sub]
      exact (sub_le_sub_right (support_le hc hne l hy) _).trans (le_max_left _ _)
    · change l (x-y) ≤ max a b
      have hh := support_le hc hne (-l) hy
      simp only [neg_apply] at hh
      rw [map_sub]
      exact (show l x - l y ≤ b by dsimp [b]; linarith).trans (le_max_right _ _)
  have hhull : centeredHull K x ⊆ {z | l z ≤ max a b} :=
    convexHull_min hsub (convex_halfSpace_le l.toLinearMap.isLinear _)
  refine ⟨?_, ?_⟩
  · by_cases hab : a ≤ b
    · rw [max_eq_right hab]
      refine ⟨x-q, subset_convexHull ℝ _ (Or.inr ⟨q,hq,rfl⟩), ?_⟩
      simp only [map_sub, neg_apply] at hq' ⊢
      dsimp [b]
      linarith
    · rw [max_eq_left (le_of_not_ge hab)]
      refine ⟨p-x, subset_convexHull ℝ _ (Or.inl ⟨p,hp,rfl⟩), ?_⟩
      rw [map_sub, hp']
  · rintro _ ⟨z,hz,rfl⟩
    exact hhull hz

theorem centered_support_max {K : Set V} (hc : IsCompact K) (hne : K.Nonempty)
    (l : V →L[ℝ] ℝ) (x : V) :
    support (centeredHull K x) l =
      max (support K l - l x) (support K (-l) + l x) :=
  (centered_support_witness hc hne l x).csSup_eq

/-- The fixed half-width and the variable imbalance are separate numbers. -/
theorem centered_support_formula {K : Set V} (hc : IsCompact K) (hne : K.Nonempty)
    (l : V →L[ℝ] ℝ) (x : V) :
    support (centeredHull K x) l =
      (support K l + support K (-l))/2 +
        |(support K l - support K (-l))/2 - l x| := by
  rw [centered_support_max hc hne]
  by_cases h : support K (-l) + l x ≤ support K l - l x
  · rw [max_eq_left h, abs_of_nonneg (by linarith)]
    ring
  · rw [max_eq_right (le_of_not_ge h), abs_of_nonpos (by linarith)]
    ring

theorem directional_halfwidth_bound {K : Set V} (hc : IsCompact K) (hne : K.Nonempty)
    (l : V →L[ℝ] ℝ) (x : V) :
    (support K l + support K (-l))/2 ≤ support (centeredHull K x) l := by
  rw [centered_support_formula hc hne]
  exact le_add_of_nonneg_right (abs_nonneg _)

/-- Every direction separately admits a balanced point inside the
convex body: midpoint of the two actual extreme witnesses. -/
theorem direction_balance_exists {K : Set V} (hc : IsCompact K) (hne : K.Nonempty)
    (hcv : Convex ℝ K) (l : V →L[ℝ] ℝ) :
    ∃ x ∈ K, support (centeredHull K x) l =
      (support K l + support K (-l))/2 := by
  obtain ⟨p,hp,hp'⟩ := (support_spec hc hne l).1
  obtain ⟨q,hq,hq'⟩ := (support_spec hc hne (-l)).1
  let x : V := (1/2 : ℝ) • p + (1/2 : ℝ) • q
  have hx : x ∈ K := hcv hp hq (by norm_num) (by norm_num) (by norm_num)
  refine ⟨x, hx, ?_⟩
  rw [centered_support_formula hc hne]
  have he : l x = (support K l - support K (-l))/2 := by
    dsimp [x]
    simp only [map_add, map_smul, smul_eq_mul, neg_apply] at hq' ⊢
    linarith
  rw [he, sub_self, abs_zero, add_zero]

/-- All support inequalities recover exact membership of the original
closed convex body, via separation of an outside point. -/
theorem mem_iff_support {K : Set V} (hc : IsCompact K) (hne : K.Nonempty)
    (hcv : Convex ℝ K) (z : V) :
    z ∈ K ↔ ∀ l : V →L[ℝ] ℝ, l z ≤ support K l := by
  constructor
  · intro hz l
    exact support_le hc hne l hz
  · intro h
    by_contra hz
    obtain ⟨l,r,hr,hzr⟩ := geometric_hahn_banach_closed_point hcv hc.isClosed hz
    obtain ⟨p,hp,hp'⟩ := (support_spec hc hne l).1
    have hs : support K l < r := hp' ▸ hr p hp
    exact (not_lt_of_ge (h l)) (hs.trans hzr)

/-- The reflected original set at c has support 2l(c)+h_K(-l). -/
theorem reflected_support {K : Set V} (hc : IsCompact K) (hne : K.Nonempty)
    (l : V →L[ℝ] ℝ) (c : V) :
    support ((fun y => (2 : ℝ) • c - y) '' K) l = 2 * l c + support K (-l) := by
  obtain ⟨q,hq,hq'⟩ := (support_spec hc hne (-l)).1
  apply IsGreatest.csSup_eq
  refine ⟨?_, ?_⟩
  · refine ⟨(2 : ℝ) • c - q, ⟨q,hq,rfl⟩, ?_⟩
    simp only [map_sub, map_smul, smul_eq_mul, neg_apply] at hq' ⊢
    linarith
  · rintro _ ⟨p,⟨y,hy,rfl⟩,rfl⟩
    have h := support_le hc hne (-l) hy
    simp only [map_sub, map_smul, smul_eq_mul, neg_apply] at h ⊢
    linarith

/-- A single shared point balancing all opposite directional supports
is equivalent to central symmetry of the original body, not just the hull. -/
theorem central_symmetry_iff_balance {K : Set V} (hc : IsCompact K)
    (hne : K.Nonempty) (hcv : Convex ℝ K) (c : V) :
    ((fun y => (2 : ℝ) • c - y) '' K = K) ↔
      ∀ l : V →L[ℝ] ℝ, support K l - support K (-l) = 2 * l c := by
  constructor
  · intro h l
    have he := reflected_support hc hne l c
    rw [h] at he
    linarith
  · intro h
    have hsub : ((fun y => (2 : ℝ) • c - y) '' K) ⊆ K := by
      rintro _ ⟨y,hy,rfl⟩
      apply (mem_iff_support hc hne hcv _).mpr
      intro l
      have hu := support_le hc hne (-l) hy
      simp only [neg_apply] at hu
      simp only [map_sub,map_smul,smul_eq_mul]
      linarith [h l]
    refine Subset.antisymm hsub ?_
    intro y hy
    have hy' : (2 : ℝ) • c - y ∈ K := hsub ⟨y,hy,rfl⟩
    exact ⟨_,hy',by abel_nf⟩

/-- Equality of the directional minimum at a common point is another
exact form of the central symmetry condition. -/
theorem central_symmetry_iff_all_minima {K : Set V} (hc : IsCompact K)
    (hne : K.Nonempty) (hcv : Convex ℝ K) (c : V) :
    ((fun y => (2 : ℝ) • c - y) '' K = K) ↔
      ∀ l : V →L[ℝ] ℝ, support (centeredHull K c) l =
        (support K l + support K (-l))/2 := by
  rw [central_symmetry_iff_balance hc hne hcv]
  constructor
  · intro h l
    rw [centered_support_formula hc hne]
    have hz : (support K l - support K (-l))/2 - l c = 0 := by linarith [h l]
    rw [hz,abs_zero,add_zero]
  · intro h l
    have he := h l
    rw [centered_support_formula hc hne] at he
    have hz : |(support K l - support K (-l))/2 - l c| = 0 := by linarith
    have := abs_eq_zero.mp hz
    linarith

/-- Centering the original reflected hull preserves its volume. -/
theorem centered_volume_eq {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    volume (centeredHull K x) = OMA.S_mo_286244.f K x := by
  rw [← centered_hull_exact]
  unfold OMA.S_mo_286244.f
  have hf : (fun y : EuclideanSpace ℝ (Fin n) => y - x) = (fun y => y + -x) := by
    funext y
    rw [sub_eq_add_neg]
  rw [hf, image_add_right, measure_preimage_add_right]

/-- In a finite Euclidean chart the coordinate interval midpoints give
the only possible common center. The other directions are still gates. -/
def coordinateCenter {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i =>
    (support K (EuclideanSpace.proj i) - support K (-EuclideanSpace.proj i))/2)

theorem center_forced_by_coordinates {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hc : IsCompact K)
    (hne : K.Nonempty) (hcv : Convex ℝ K) (c : EuclideanSpace ℝ (Fin n))
    (hs : (fun y => (2 : ℝ) • c - y) '' K = K) :
    c = coordinateCenter K := by
  have h := (central_symmetry_iff_balance hc hne hcv c).mp hs
  ext i
  change c i = (support K (EuclideanSpace.proj i) - support K (-EuclideanSpace.proj i))/2
  have hi := h (EuclideanSpace.proj i)
  change _ = 2 * c i at hi
  linarith

theorem symmetry_candidate_iff {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hc : IsCompact K)
    (hne : K.Nonempty) (hcv : Convex ℝ K) :
    (∃ c : EuclideanSpace ℝ (Fin n), (fun y => (2 : ℝ) • c - y) '' K = K) ↔
      ∀ l : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ,
        support K l - support K (-l) = 2 * l (coordinateCenter K) := by
  constructor
  · rintro ⟨c,hs⟩
    have h := center_forced_by_coordinates hc hne hcv c hs
    subst c
    exact (central_symmetry_iff_balance hc hne hcv _).mp hs
  · intro h
    exact ⟨coordinateCenter K, (central_symmetry_iff_balance hc hne hcv _).mpr h⟩

section Hexagon
open OMA.P_mo_286244
open OMA.S_mo_286244 (f)

def coord0 : E →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0
def vx : E := !₂[1/3,0]
def vy : E := !₂[0,1]

theorem vx_mem : vx ∈ K := by simp [vx,K]
theorem vy_mem : vy ∈ K := by simp [vy,K]
theorem vx_boundary : vx ∈ frontier K := by
  rw [frontier, K_closed.closure_eq]
  refine ⟨vx_mem, ?_⟩
  intro hx
  have hh := interior_lt _ hx
  norm_num [vx] at hh

theorem vy_boundary : vy ∈ frontier K := by
  rw [frontier, K_closed.closure_eq]
  refine ⟨vy_mem, ?_⟩
  intro hx
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx
  obtain ⟨r,hr,hball⟩ := hx
  have h : vy + (r/2) • EuclideanSpace.single 1 1 ∈ K := by
    apply hball
    rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul, PiLp.norm_single,
      norm_one,mul_one,Real.norm_eq_abs,abs_of_pos (by linarith)]
    linarith
  have hu := (abs_le.mp h.2.1).2
  norm_num [vy, PiLp.single_apply] at hu
  linarith

theorem hexagon_support_pos : support K coord0 = 1/3 := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨vx,vx_mem,rfl⟩, ?_⟩
  rintro _ ⟨z,hz,rfl⟩
  change z 0 ≤ 1/3
  linarith [(abs_le.mp hz.1).2]

theorem hexagon_support_neg : support K (-coord0) = 1/3 := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨-vx,K_neg vx vx_mem,by simp [coord0,vx]⟩, ?_⟩
  rintro _ ⟨z,hz,rfl⟩
  change -(z 0) ≤ 1/3
  linarith [(abs_le.mp hz.1).1]

/-- In the actual counterexample equal boundary volume is compatible
with distinct support readings, so volume constancy cannot be
replaced by constancy of the full reflected shape. -/
theorem equal_volume_different_support :
    f K vx = f K vy ∧
      support (centeredHull K vx) coord0 = 2/3 ∧
      support (centeredHull K vy) coord0 = 1/3 := by
  have hn : K.Nonempty := ⟨vx,vx_mem⟩
  refine ⟨(EllipsoidBoundary.hexagon_constant _ vx_boundary).trans
    (EllipsoidBoundary.hexagon_constant _ vy_boundary).symm, ?_, ?_⟩
  · rw [centered_support_formula K_compact hn, hexagon_support_pos, hexagon_support_neg]
    change (1/3+1/3)/2 + |(1/3-1/3)/2 - (1/3 : ℝ)| = 2/3
    norm_num
  · rw [centered_support_formula K_compact hn, hexagon_support_pos, hexagon_support_neg]
    change (1/3+1/3)/2 + |(1/3-1/3)/2 - (0 : ℝ)| = 1/3
    norm_num
end Hexagon

#print axioms support_spec
#print axioms support_le
#print axioms centered_hull_exact
#print axioms centered_support_witness
#print axioms centered_support_max
#print axioms centered_support_formula
#print axioms directional_halfwidth_bound
#print axioms direction_balance_exists
#print axioms mem_iff_support
#print axioms reflected_support
#print axioms central_symmetry_iff_balance
#print axioms central_symmetry_iff_all_minima
#print axioms centered_volume_eq
#print axioms center_forced_by_coordinates
#print axioms symmetry_candidate_iff
#print axioms vx_boundary
#print axioms vy_boundary
#print axioms hexagon_support_pos
#print axioms hexagon_support_neg
#print axioms equal_volume_different_support
end EllipsoidBoundary.Support
