import LatticeParallelogramCounterexample

/-! The tight height does not lock the shear. The lower and upper integral
row origins determine the entire affine strip, and per-vertex constraints
are exact integer intervals rather than a heuristic rounding operation. -/
namespace SignalY.LatticeParallelogram
open MeasureTheory Set
noncomputable section

def shearLow (a b m H : ℤ) (p : ZPoint) : ℤ :=
  integerStripHigh (p.2-b) (H*(p.1-a-m))

def shearHigh (a b H : ℤ) (p : ZPoint) : ℤ :=
  integerStripLow (p.2-b) (H*(p.1-a))

theorem strip_bottom_membership (a b m k H : ℤ) (p : ZPoint)
    (hm : 0 < m) (hH : 0 < H) (hp : p.2 = b) :
    latticePt p ∈ para (latticePt (a,b)) (latticePt (m,0)) (latticePt (k,H)) ↔
    a ≤ p.1 ∧ p.1 ≤ a+m := by
  rw [strip_membership a b m k H p hm hH,hp]
  simp only [le_refl,true_and,sub_self,mul_zero,sub_zero]
  constructor
  · rintro ⟨_,h1,h2⟩
    exact ⟨le_of_not_gt (fun h => (not_lt_of_ge h1) (mul_lt_mul_of_pos_left h hH)),
      le_of_not_gt (fun h => (not_lt_of_ge h2) (mul_lt_mul_of_pos_left h hH))⟩
  · rintro ⟨h1,h2⟩
    exact ⟨by linarith,mul_le_mul_of_nonneg_left h1 hH.le,mul_le_mul_of_nonneg_left h2 hH.le⟩

theorem strip_positive_row_shear_interval (a b m k H : ℤ) (p : ZPoint)
    (hm : 0 < m) (hH : 0 < H) (hp : b < p.2) :
    latticePt p ∈ para (latticePt (a,b)) (latticePt (m,0)) (latticePt (k,H)) ↔
      p.2 ≤ b+H ∧ shearLow a b m H p ≤ k ∧ k ≤ shearHigh a b H p := by
  have hd : 0 < p.2-b := sub_pos.mpr hp
  rw [strip_membership a b m k H p hm hH]
  unfold shearLow shearHigh
  rw [← strip_high_iff _ _ _ hd,← strip_low_iff _ _ _ hd]
  constructor
  · rintro ⟨_,hy,h1,h2⟩
    exact ⟨hy,by nlinarith,by nlinarith⟩
  · rintro ⟨hy,h1,h2⟩
    exact ⟨hp.le,hy,by nlinarith,by nlinarith⟩

theorem strip_endpoint_membership (a c b m H : ℤ) (p : ZPoint)
    (hm : 0 < m) (hH : 0 < H) :
    latticePt p ∈ para (latticePt (a,b)) (latticePt (m,0)) (latticePt (c-a,H)) ↔
      b ≤ p.2 ∧ p.2 ≤ b+H ∧
      H*(p.1-m) ≤ (H-(p.2-b))*a+(p.2-b)*c ∧
      (H-(p.2-b))*a+(p.2-b)*c ≤ H*p.1 := by
  rw [strip_membership a b m (c-a) H p hm hH]
  constructor <;> rintro ⟨h1,h2,h3,h4⟩
  · exact ⟨h1,h2,by nlinarith,by nlinarith⟩
  · exact ⟨h1,h2,by nlinarith,by nlinarith⟩

theorem strip_endpoint_hull_iff (S : Set ZPoint) (a c b m H : ℤ)
    (hm : 0 < m) (hH : 0 < H) :
    convexHull ℝ (latticePt '' S) ⊆
      para (latticePt (a,b)) (latticePt (m,0)) (latticePt (c-a,H)) ↔
    ∀ p ∈ S, b ≤ p.2 ∧ p.2 ≤ b+H ∧
      H*(p.1-m) ≤ (H-(p.2-b))*a+(p.2-b)*c ∧
      (H-(p.2-b))*a+(p.2-b)*c ≤ H*p.1 := by
  constructor
  · intro hs p hp
    exact (strip_endpoint_membership a c b m H p hm hH).mp
      (hs (subset_convexHull ℝ _ ⟨p,hp,rfl⟩))
  · intro hs
    apply (lattice_hull_membership_iff _ _ _ _ (by simpa [idet] using mul_pos hm hH)).2
    intro p hp
    exact (integer_membership_iff _ _ _ _ (by simpa [idet] using mul_pos hm hH)).mp
      ((strip_endpoint_membership a c b m H p hm hH).mpr (hs p hp))

/-- At a fixed lower-row origin every feasible shear is in the
intersection of the exact intervals of positive-row vertices. -/
theorem fixed_origin_shear_iff (S : Set ZPoint) (a b m k H : ℤ)
    (hm : 0 < m) (hH : 0 < H)
    (hrows : ∀ p ∈ S, b ≤ p.2 ∧ p.2 ≤ b+H) :
    convexHull ℝ (latticePt '' S) ⊆
      para (latticePt (a,b)) (latticePt (m,0)) (latticePt (k,H)) ↔
      (∀ p ∈ S, p.2 = b → a ≤ p.1 ∧ p.1 ≤ a+m) ∧
      (∀ p ∈ S, b < p.2 → shearLow a b m H p ≤ k ∧ k ≤ shearHigh a b H p) := by
  constructor
  · intro hs
    constructor
    · intro p hp hy
      exact (strip_bottom_membership a b m k H p hm hH hy).mp
        (hs (subset_convexHull ℝ _ ⟨p,hp,rfl⟩))
    · intro p hp hy
      exact ((strip_positive_row_shear_interval a b m k H p hm hH hy).mp
        (hs (subset_convexHull ℝ _ ⟨p,hp,rfl⟩))).2
  · rintro ⟨hb,hi⟩
    apply (lattice_hull_membership_iff _ _ _ _ (by simpa [idet] using mul_pos hm hH)).2
    intro p hp
    apply (integer_membership_iff _ _ _ _ (by simpa [idet] using mul_pos hm hH)).mp
    by_cases he : p.2 = b
    · exact (strip_bottom_membership a b m k H p hm hH he).mpr (hb p hp he)
    · have hpos : b < p.2 := lt_of_le_of_ne (hrows p hp).1 (fun hh => he hh.symm)
      exact (strip_positive_row_shear_interval a b m k H p hm hH hpos).mpr
        ⟨(hrows p hp).2,hi p hp hpos⟩

theorem fixed_origin_shear_between (S : Set ZPoint) (a b m H k₁ k k₂ : ℤ)
    (hm : 0 < m) (hH : 0 < H)
    (hrows : ∀ p ∈ S, b ≤ p.2 ∧ p.2 ≤ b+H)
    (h₁ : k₁ ≤ k) (h₂ : k ≤ k₂)
    (hs₁ : convexHull ℝ (latticePt '' S) ⊆
      para (latticePt (a,b)) (latticePt (m,0)) (latticePt (k₁,H)))
    (hs₂ : convexHull ℝ (latticePt '' S) ⊆
      para (latticePt (a,b)) (latticePt (m,0)) (latticePt (k₂,H))) :
    convexHull ℝ (latticePt '' S) ⊆
      para (latticePt (a,b)) (latticePt (m,0)) (latticePt (k,H)) := by
  have hleft := (fixed_origin_shear_iff S a b m k₁ H hm hH hrows).mp hs₁
  have hright := (fixed_origin_shear_iff S a b m k₂ H hm hH hrows).mp hs₂
  apply (fixed_origin_shear_iff S a b m k H hm hH hrows).mpr
  exact ⟨hleft.1,fun p hp hy => ⟨((hleft.2 p hp hy).1).trans h₁,h₂.trans (hright.2 p hp hy).2⟩⟩

/-- The required max lower and min upper are attained by original vertices.
No candidate shear is discarded by the interval intersection. -/
theorem exact_shear_interval (S : Set ZPoint) (a b m H k L U : ℤ)
    (hm : 0 < m) (hH : 0 < H)
    (hrows : ∀ p ∈ S, b ≤ p.2 ∧ p.2 ≤ b+H)
    (hbottom : ∀ p ∈ S, p.2 = b → a ≤ p.1 ∧ p.1 ≤ a+m)
    (hbound : ∀ p ∈ S, b < p.2 → shearLow a b m H p ≤ L ∧ U ≤ shearHigh a b H p)
    (hL : ∃ p ∈ S, b < p.2 ∧ shearLow a b m H p = L)
    (hU : ∃ p ∈ S, b < p.2 ∧ shearHigh a b H p = U) :
    convexHull ℝ (latticePt '' S) ⊆
      para (latticePt (a,b)) (latticePt (m,0)) (latticePt (k,H)) ↔ L ≤ k ∧ k ≤ U := by
  rw [fixed_origin_shear_iff S a b m k H hm hH hrows]
  constructor
  · rintro ⟨_,hi⟩
    obtain ⟨p,hp,hy,he⟩ := hL
    obtain ⟨q,hq,hz,hf⟩ := hU
    have hl := (hi p hp hy).1
    have hu := (hi q hq hz).2
    rw [he] at hl; rw [hf] at hu
    exact ⟨hl,hu⟩
  · rintro ⟨hl,hu⟩
    exact ⟨hbottom,fun p hp hy => ⟨(hbound p hp hy).1.trans hl,hu.trans (hbound p hp hy).2⟩⟩

theorem strip_width_monotone (S : Set ZPoint) (a b m M k H : ℤ)
    (hm : 0 < m) (hH : 0 < H) (hM : m ≤ M)
    (hs : convexHull ℝ (latticePt '' S) ⊆
      para (latticePt (a,b)) (latticePt (m,0)) (latticePt (k,H))) :
    convexHull ℝ (latticePt '' S) ⊆
      para (latticePt (a,b)) (latticePt (M,0)) (latticePt (k,H)) := by
  have h := (strip_hull_iff S a b m k H hm hH).mp hs
  apply (strip_hull_iff S a b M k H (hm.trans_le hM) hH).mpr
  intro p hp
  exact ⟨(h p hp).1,(h p hp).2.1,(h p hp).2.2.1,
    (h p hp).2.2.2.trans (mul_le_mul_of_nonneg_left (by omega) hH.le)⟩

theorem fixed_height_budget_iff (S : Set ZPoint) (a b k H K : ℤ)
    (hH : 0 < H) (hHK : H ≤ K) :
    (∃ m : ℤ, 0 < m ∧ m*H ≤ K ∧
      convexHull ℝ (latticePt '' S) ⊆
        para (latticePt (a,b)) (latticePt (m,0)) (latticePt (k,H))) ↔
      convexHull ℝ (latticePt '' S) ⊆
        para (latticePt (a,b)) (latticePt (K/H,0)) (latticePt (k,H)) := by
  constructor
  · rintro ⟨m,hm,hK,hs⟩
    exact strip_width_monotone S a b m (K/H) k H hm hH ((Int.le_ediv_iff_mul_le hH).mpr hK) hs
  · intro hs
    have hM : 1 ≤ K/H := (Int.le_ediv_iff_mul_le hH).mpr (by simpa using hHK)
    exact ⟨K/H,by omega,(Int.le_ediv_iff_mul_le hH).mp le_rfl,hs⟩

theorem fixed_height_offset_bound (a b m k H K : ℤ) (p q : ZPoint)
    (hm : 0 < m) (hH : 0 < H) (hK : m*H ≤ K)
    (hp : p.2 = b) (hq : q.2 = b+H)
    (hP : latticePt p ∈ para (latticePt (a,b)) (latticePt (m,0)) (latticePt (k,H)))
    (hQ : latticePt q ∈ para (latticePt (a,b)) (latticePt (m,0)) (latticePt (k,H))) :
    |k-(q.1-p.1)| ≤ K/H := by
  have h1 := (strip_bottom_membership a b m k H p hm hH hp).mp hP
  have h2 := (strip_membership a b m k H q hm hH).mp hQ
  rw [hq,add_sub_cancel_left] at h2
  have h3 : a+k ≤ q.1 := by
    by_contra! hn
    have hh := mul_lt_mul_of_pos_left hn hH
    nlinarith [h2.2.2.1]
  have h4 : q.1 ≤ a+k+m := by
    by_contra! hn
    have hh := mul_lt_mul_of_pos_left hn hH
    nlinarith [h2.2.2.2]
  have hM := (Int.le_ediv_iff_mul_le hH).mpr hK
  exact (abs_le.mpr ⟨by linarith [h1.1,h4],by linarith [h1.2,h3]⟩ : |k-(q.1-p.1)| ≤ m).trans hM

def stressShearChart : Set ZPoint :=
  {(-5,-11),(-2,-6),(3,3),(0,2),(-2,1),(-4,-6)}

theorem stress_shear_chart_exact :
    latticeChart (1,-2) (0,1) '' stressHexagon = stressShearChart := by
  ext q
  constructor
  · rintro ⟨p,hp,rfl⟩
    simp only [stressHexagon,Set.mem_insert_iff,Set.mem_singleton_iff] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [stressShearChart,latticeChart,idet]
  · intro hq
    simp only [stressShearChart,Set.mem_insert_iff,Set.mem_singleton_iff] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨(-5,-1),by simp [stressHexagon],by norm_num [latticeChart,idet]⟩
    · exact ⟨(-2,-2),by simp [stressHexagon],by norm_num [latticeChart,idet]⟩
    · exact ⟨(3,-3),by simp [stressHexagon],by norm_num [latticeChart,idet]⟩
    · exact ⟨(0,2),by simp [stressHexagon],by norm_num [latticeChart,idet]⟩
    · exact ⟨(-2,5),by simp [stressHexagon],by norm_num [latticeChart,idet]⟩
    · exact ⟨(-4,2),by simp [stressHexagon],by norm_num [latticeChart,idet]⟩

theorem stress_unique_fixed_shear (k : ℤ) :
    convexHull ℝ (latticePt '' stressShearChart) ⊆
      para (latticePt (-8,-11)) (latticePt (4,0)) (latticePt (k,14)) ↔ k = 7 := by
  have hrows : ∀ p ∈ stressShearChart, -11 ≤ p.2 ∧ p.2 ≤ -11+14 := by
    intro p hp
    simp only [stressShearChart,Set.mem_insert_iff,Set.mem_singleton_iff] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  have hbottom : ∀ p ∈ stressShearChart, p.2 = -11 → -8 ≤ p.1 ∧ p.1 ≤ -8+4 := by
    intro p hp
    simp only [stressShearChart,Set.mem_insert_iff,Set.mem_singleton_iff] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  have hbound : ∀ p ∈ stressShearChart, -11 < p.2 →
      shearLow (-8) (-11) 4 14 p ≤ 7 ∧ 7 ≤ shearHigh (-8) (-11) 14 p := by
    intro p hp
    simp only [stressShearChart,Set.mem_insert_iff,Set.mem_singleton_iff] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;>
      norm_num [shearLow,shearHigh,integerStripLow,integerStripHigh]
  have hl : ∃ p ∈ stressShearChart, -11 < p.2 ∧ shearLow (-8) (-11) 4 14 p = 7 :=
    ⟨(3,3),by simp [stressShearChart],by norm_num,by norm_num [shearLow,integerStripHigh]⟩
  have hu : ∃ p ∈ stressShearChart, -11 < p.2 ∧ shearHigh (-8) (-11) 14 p = 7 :=
    ⟨(-2,1),by simp [stressShearChart],by norm_num,by norm_num [shearHigh,integerStripLow]⟩
  rw [exact_shear_interval stressShearChart (-8) (-11) 4 14 k 7 7 (by norm_num) (by norm_num)
    hrows hbottom hbound hl hu]
  omega

def shortPentagon : Set ZPoint := {(-3,0),(4,1),(5,3),(5,5),(3,4)}

theorem short_pentagon_tight_enclosure :
    convexHull ℝ (latticePt '' shortPentagon) ⊆
      para (latticePt (4,1)) (latticePt (6,5)) (latticePt (-7,-1)) ∧
    area (para (latticePt (4,1)) (latticePt (6,5)) (latticePt (-7,-1))) ≤
      2*area (convexHull ℝ (latticePt '' shortPentagon)) := by
  constructor
  · apply (lattice_hull_membership_iff _ _ _ _ (by norm_num [idet])).2
    intro p hp
    simp only [shortPentagon,Set.mem_insert_iff,Set.mem_singleton_iff] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl <;> norm_num [idet,zsub]
  · let F := convexHull ℝ (latticePt '' shortPentagon)
    have hfinite : (latticePt '' shortPentagon).Finite := by
      unfold shortPentagon; exact (by simp : ({(-3,0),(4,1),(5,3),(5,5),(3,4)}:Set ZPoint).Finite).image latticePt
    have hmem : ∀ p ∈ shortPentagon, latticePt p ∈ F := by
      intro p hp; exact subset_convexHull ℝ _ ⟨p,hp,rfl⟩
    have hh := chord_det_area_lower F (latticePt (-3,0)) (latticePt (5,3))
      (latticePt (4,1)) (latticePt (5,5)) (convex_convexHull ℝ _)
      (hfinite.isCompact_convexHull ℝ).measure_ne_top
      (hmem _ (by simp [shortPentagon])) (hmem _ (by simp [shortPentagon]))
      (hmem _ (by simp [shortPentagon])) (hmem _ (by simp [shortPentagon]))
      (by norm_num [latticePt])
      (by rw [lattice_sub,lattice_sub,idet_cast]; norm_num [idet,zsub])
      (by rw [lattice_sub,lattice_sub,idet_cast]; norm_num [idet,zsub])
    rw [lattice_sub,lattice_sub,lattice_sub,idet_cast,idet_cast] at hh
    rw [exact_para_area,idet_cast]
    norm_num [idet,zsub] at hh ⊢
    exact hh

theorem short_pentagon_tight_height :
    idet (6,5) (1,1) = 1 ∧
    (∀ p ∈ shortPentagon, -14 ≤ idet (6,5) p ∧ idet (6,5) p ≤ 15) ∧
    idet (6,5) (-7,-1) = 29 := by
  refine ⟨by norm_num [idet],?_,by norm_num [idet]⟩
  intro p hp
  simp only [shortPentagon,Set.mem_insert_iff,Set.mem_singleton_iff] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl <;> norm_num [idet]

def shortPairCharts : Set (ZPoint × ZPoint × ℤ × ℤ) :=
  {((0,1),(-1,0),-5,8),
   ((1,-3),(0,1),-9,29),
   ((1,2),(0,1),-7,13),
   ((1,4),(0,1),-17,29),
   ((2,-1),(1,0),-3,18),
   ((2,1),(-1,0),-2,7),
   ((3,2),(1,1),-5,11),
   ((7,1),(-1,0),3,27),
   ((8,3),(-3,-1),-4,29),
   ((8,5),(3,2),-12,29)}

/-- All ten tested original-pair charts are excluded at budget 31.
The enumeration of the ten directions is kept in the reproducible script. -/
theorem short_pair_charts_fail (d w : ZPoint) (b H a k m : ℤ)
    (hcase : (d,w,b,H) ∈ shortPairCharts)
    (hm : 0 < m) (hK : m*H ≤ 31)
    (hcover : convexHull ℝ (latticePt '' (latticeChart d w '' shortPentagon)) ⊆
      para (latticePt (a,b)) (latticePt (m,0)) (latticePt (k,H))) : False := by
  simp only [shortPairCharts,Set.mem_insert_iff,Set.mem_singleton_iff,Prod.mk.injEq] at hcase
  rcases hcase with hcase|hcase|hcase|hcase|hcase|hcase|hcase|hcase|hcase|hcase
  · rcases hcase with ⟨rfl,rfl,rfl,rfl⟩
    have hM : m ≤ 3 := by omega
    have hs := strip_width_monotone _ _ _ _ 3 _ _ hm (by norm_num) hM hcover
    have p0 := (strip_membership a (-5) 3 k 8 (latticeChart (0,1) (-1,0) (-3,0))
      (by norm_num) (by norm_num)).mp
      (hs (subset_convexHull ℝ _ ⟨latticeChart (0,1) (-1,0) (-3,0),⟨(-3,0),by simp [shortPentagon],rfl⟩,rfl⟩))
    have p1 := (strip_membership a (-5) 3 k 8 (latticeChart (0,1) (-1,0) (4,1))
      (by norm_num) (by norm_num)).mp
      (hs (subset_convexHull ℝ _ ⟨latticeChart (0,1) (-1,0) (4,1),⟨(4,1),by simp [shortPentagon],rfl⟩,rfl⟩))
    have p2 := (strip_membership a (-5) 3 k 8 (latticeChart (0,1) (-1,0) (5,3))
      (by norm_num) (by norm_num)).mp
      (hs (subset_convexHull ℝ _ ⟨latticeChart (0,1) (-1,0) (5,3),⟨(5,3),by simp [shortPentagon],rfl⟩,rfl⟩))
    have p3 := (strip_membership a (-5) 3 k 8 (latticeChart (0,1) (-1,0) (5,5))
      (by norm_num) (by norm_num)).mp
      (hs (subset_convexHull ℝ _ ⟨latticeChart (0,1) (-1,0) (5,5),⟨(5,5),by simp [shortPentagon],rfl⟩,rfl⟩))
    have p4 := (strip_membership a (-5) 3 k 8 (latticeChart (0,1) (-1,0) (3,4))
      (by norm_num) (by norm_num)).mp
      (hs (subset_convexHull ℝ _ ⟨latticeChart (0,1) (-1,0) (3,4),⟨(3,4),by simp [shortPentagon],rfl⟩,rfl⟩))
    norm_num [latticeChart,idet] at p0 p1 p2 p3 p4
    omega
  · rcases hcase with ⟨rfl,rfl,rfl,rfl⟩
    have hM : m ≤ 1 := by omega
    have hs := strip_width_monotone _ _ _ _ 1 _ _ hm (by norm_num) hM hcover
    have p0 := (strip_membership a (-9) 1 k 29 (latticeChart (1,-3) (0,1) (-3,0))
      (by norm_num) (by norm_num)).mp
      (hs (subset_convexHull ℝ _ ⟨latticeChart (1,-3) (0,1) (-3,0),⟨(-3,0),by simp [shortPentagon],rfl⟩,rfl⟩))
    have p1 := (strip_membership a (-9) 1 k 29 (latticeChart (1,-3) (0,1) (4,1))
      (by norm_num) (by norm_num)).mp
      (hs (subset_convexHull ℝ _ ⟨latticeChart (1,-3) (0,1) (4,1),⟨(4,1),by simp [shortPentagon],rfl⟩,rfl⟩))
    have p2 := (strip_membership a (-9) 1 k 29 (latticeChart (1,-3) (0,1) (5,3))
      (by norm_num) (by norm_num)).mp
      (hs (subset_convexHull ℝ _ ⟨latticeChart (1,-3) (0,1) (5,3),⟨(5,3),by simp [shortPentagon],rfl⟩,rfl⟩))
    have p3 := (strip_membership a (-9) 1 k 29 (latticeChart (1,-3) (0,1) (5,5))
      (by norm_num) (by norm_num)).mp
      (hs (subset_convexHull ℝ _ ⟨latticeChart (1,-3) (0,1) (5,5),⟨(5,5),by simp [shortPentagon],rfl⟩,rfl⟩))
    have p4 := (strip_membership a (-9) 1 k 29 (latticeChart (1,-3) (0,1) (3,4))
      (by norm_num) (by norm_num)).mp
      (hs (subset_convexHull ℝ _ ⟨latticeChart (1,-3) (0,1) (3,4),⟨(3,4),by simp [shortPentagon],rfl⟩,rfl⟩))
    norm_num [latticeChart,idet] at p0 p1 p2 p3 p4
    omega
  · rcases hcase with ⟨rfl,rfl,rfl,rfl⟩
    have hM : m ≤ 2 := by omega
    have hs := strip_width_monotone _ _ _ _ 2 _ _ hm (by norm_num) hM hcover
    have p0 := (strip_membership a (-7) 2 k 13 (latticeChart (1,2) (0,1) (-3,0))
      (by norm_num) (by norm_num)).mp
      (hs (subset_convexHull ℝ _ ⟨latticeChart (1,2) (0,1) (-3,0),⟨(-3,0),by simp [shortPentagon],rfl⟩,rfl⟩))
    have p1 := (strip_membership a (-7) 2 k 13 (latticeChart (1,2) (0,1) (4,1))
      (by norm_num) (by norm_num)).mp
      (hs (subset_convexHull ℝ _ ⟨latticeChart (1,2) (0,1) (4,1),⟨(4,1),by simp [shortPentagon],rfl⟩,rfl⟩))
    have p2 := (strip_membership a (-7) 2 k 13 (latticeChart (1,2) (0,1) (5,3))
      (by norm_num) (by norm_num)).mp
      (hs (subset_convexHull ℝ _ ⟨latticeChart (1,2) (0,1) (5,3),⟨(5,3),by simp [shortPentagon],rfl⟩,rfl⟩))
    have p3 := (strip_membership a (-7) 2 k 13 (latticeChart (1,2) (0,1) (5,5))
      (by norm_num) (by norm_num)).mp
      (hs (subset_convexHull ℝ _ ⟨latticeChart (1,2) (0,1) (5,5),⟨(5,5),by simp [shortPentagon],rfl⟩,rfl⟩))
    have p4 := (strip_membership a (-7) 2 k 13 (latticeChart (1,2) (0,1) (3,4))
      (by norm_num) (by norm_num)).mp
      (hs (subset_convexHull ℝ _ ⟨latticeChart (1,2) (0,1) (3,4),⟨(3,4),by simp [shortPentagon],rfl⟩,rfl⟩))
    norm_num [latticeChart,idet] at p0 p1 p2 p3 p4
    omega
  · rcases hcase with ⟨rfl,rfl,rfl,rfl⟩
    have hM : m ≤ 1 := by omega
    have hs := strip_width_monotone _ _ _ _ 1 _ _ hm (by norm_num) hM hcover
    have p0 := (strip_membership a (-17) 1 k 29 (latticeChart (1,4) (0,1) (-3,0))
      (by norm_num) (by norm_num)).mp
      (hs (subset_convexHull ℝ _ ⟨latticeChart (1,4) (0,1) (-3,0),⟨(-3,0),by simp [shortPentagon],rfl⟩,rfl⟩))
    have p1 := (strip_membership a (-17) 1 k 29 (latticeChart (1,4) (0,1) (4,1))
      (by norm_num) (by norm_num)).mp
      (hs (subset_convexHull ℝ _ ⟨latticeChart (1,4) (0,1) (4,1),⟨(4,1),by simp [shortPentagon],rfl⟩,rfl⟩))
    have p2 := (strip_membership a (-17) 1 k 29 (latticeChart (1,4) (0,1) (5,3))
      (by norm_num) (by norm_num)).mp
      (hs (subset_convexHull ℝ _ ⟨latticeChart (1,4) (0,1) (5,3),⟨(5,3),by simp [shortPentagon],rfl⟩,rfl⟩))
    have p3 := (strip_membership a (-17) 1 k 29 (latticeChart (1,4) (0,1) (5,5))
      (by norm_num) (by norm_num)).mp
      (hs (subset_convexHull ℝ _ ⟨latticeChart (1,4) (0,1) (5,5),⟨(5,5),by simp [shortPentagon],rfl⟩,rfl⟩))
    have p4 := (strip_membership a (-17) 1 k 29 (latticeChart (1,4) (0,1) (3,4))
      (by norm_num) (by norm_num)).mp
      (hs (subset_convexHull ℝ _ ⟨latticeChart (1,4) (0,1) (3,4),⟨(3,4),by simp [shortPentagon],rfl⟩,rfl⟩))
    norm_num [latticeChart,idet] at p0 p1 p2 p3 p4
    omega
  · rcases hcase with ⟨rfl,rfl,rfl,rfl⟩
    have hM : m ≤ 1 := by omega
    have hs := strip_width_monotone _ _ _ _ 1 _ _ hm (by norm_num) hM hcover
    have p0 := (strip_membership a (-3) 1 k 18 (latticeChart (2,-1) (1,0) (-3,0))
      (by norm_num) (by norm_num)).mp
      (hs (subset_convexHull ℝ _ ⟨latticeChart (2,-1) (1,0) (-3,0),⟨(-3,0),by simp [shortPentagon],rfl⟩,rfl⟩))
    have p1 := (strip_membership a (-3) 1 k 18 (latticeChart (2,-1) (1,0) (4,1))
      (by norm_num) (by norm_num)).mp
      (hs (subset_convexHull ℝ _ ⟨latticeChart (2,-1) (1,0) (4,1),⟨(4,1),by simp [shortPentagon],rfl⟩,rfl⟩))
    have p2 := (strip_membership a (-3) 1 k 18 (latticeChart (2,-1) (1,0) (5,3))
      (by norm_num) (by norm_num)).mp
      (hs (subset_convexHull ℝ _ ⟨latticeChart (2,-1) (1,0) (5,3),⟨(5,3),by simp [shortPentagon],rfl⟩,rfl⟩))
    have p3 := (strip_membership a (-3) 1 k 18 (latticeChart (2,-1) (1,0) (5,5))
      (by norm_num) (by norm_num)).mp
      (hs (subset_convexHull ℝ _ ⟨latticeChart (2,-1) (1,0) (5,5),⟨(5,5),by simp [shortPentagon],rfl⟩,rfl⟩))
    have p4 := (strip_membership a (-3) 1 k 18 (latticeChart (2,-1) (1,0) (3,4))
      (by norm_num) (by norm_num)).mp
      (hs (subset_convexHull ℝ _ ⟨latticeChart (2,-1) (1,0) (3,4),⟨(3,4),by simp [shortPentagon],rfl⟩,rfl⟩))
    norm_num [latticeChart,idet] at p0 p1 p2 p3 p4
    omega
  · rcases hcase with ⟨rfl,rfl,rfl,rfl⟩
    have hM : m ≤ 4 := by omega
    have hs := strip_width_monotone _ _ _ _ 4 _ _ hm (by norm_num) hM hcover
    have p0 := (strip_membership a (-2) 4 k 7 (latticeChart (2,1) (-1,0) (-3,0))
      (by norm_num) (by norm_num)).mp
      (hs (subset_convexHull ℝ _ ⟨latticeChart (2,1) (-1,0) (-3,0),⟨(-3,0),by simp [shortPentagon],rfl⟩,rfl⟩))
    have p1 := (strip_membership a (-2) 4 k 7 (latticeChart (2,1) (-1,0) (4,1))
      (by norm_num) (by norm_num)).mp
      (hs (subset_convexHull ℝ _ ⟨latticeChart (2,1) (-1,0) (4,1),⟨(4,1),by simp [shortPentagon],rfl⟩,rfl⟩))
    have p2 := (strip_membership a (-2) 4 k 7 (latticeChart (2,1) (-1,0) (5,3))
      (by norm_num) (by norm_num)).mp
      (hs (subset_convexHull ℝ _ ⟨latticeChart (2,1) (-1,0) (5,3),⟨(5,3),by simp [shortPentagon],rfl⟩,rfl⟩))
    have p3 := (strip_membership a (-2) 4 k 7 (latticeChart (2,1) (-1,0) (5,5))
      (by norm_num) (by norm_num)).mp
      (hs (subset_convexHull ℝ _ ⟨latticeChart (2,1) (-1,0) (5,5),⟨(5,5),by simp [shortPentagon],rfl⟩,rfl⟩))
    have p4 := (strip_membership a (-2) 4 k 7 (latticeChart (2,1) (-1,0) (3,4))
      (by norm_num) (by norm_num)).mp
      (hs (subset_convexHull ℝ _ ⟨latticeChart (2,1) (-1,0) (3,4),⟨(3,4),by simp [shortPentagon],rfl⟩,rfl⟩))
    norm_num [latticeChart,idet] at p0 p1 p2 p3 p4
    omega
  · rcases hcase with ⟨rfl,rfl,rfl,rfl⟩
    have hM : m ≤ 2 := by omega
    have hs := strip_width_monotone _ _ _ _ 2 _ _ hm (by norm_num) hM hcover
    have p0 := (strip_membership a (-5) 2 k 11 (latticeChart (3,2) (1,1) (-3,0))
      (by norm_num) (by norm_num)).mp
      (hs (subset_convexHull ℝ _ ⟨latticeChart (3,2) (1,1) (-3,0),⟨(-3,0),by simp [shortPentagon],rfl⟩,rfl⟩))
    have p1 := (strip_membership a (-5) 2 k 11 (latticeChart (3,2) (1,1) (4,1))
      (by norm_num) (by norm_num)).mp
      (hs (subset_convexHull ℝ _ ⟨latticeChart (3,2) (1,1) (4,1),⟨(4,1),by simp [shortPentagon],rfl⟩,rfl⟩))
    have p2 := (strip_membership a (-5) 2 k 11 (latticeChart (3,2) (1,1) (5,3))
      (by norm_num) (by norm_num)).mp
      (hs (subset_convexHull ℝ _ ⟨latticeChart (3,2) (1,1) (5,3),⟨(5,3),by simp [shortPentagon],rfl⟩,rfl⟩))
    have p3 := (strip_membership a (-5) 2 k 11 (latticeChart (3,2) (1,1) (5,5))
      (by norm_num) (by norm_num)).mp
      (hs (subset_convexHull ℝ _ ⟨latticeChart (3,2) (1,1) (5,5),⟨(5,5),by simp [shortPentagon],rfl⟩,rfl⟩))
    have p4 := (strip_membership a (-5) 2 k 11 (latticeChart (3,2) (1,1) (3,4))
      (by norm_num) (by norm_num)).mp
      (hs (subset_convexHull ℝ _ ⟨latticeChart (3,2) (1,1) (3,4),⟨(3,4),by simp [shortPentagon],rfl⟩,rfl⟩))
    norm_num [latticeChart,idet] at p0 p1 p2 p3 p4
    omega
  · rcases hcase with ⟨rfl,rfl,rfl,rfl⟩
    have hM : m ≤ 1 := by omega
    have hs := strip_width_monotone _ _ _ _ 1 _ _ hm (by norm_num) hM hcover
    have p0 := (strip_membership a (3) 1 k 27 (latticeChart (7,1) (-1,0) (-3,0))
      (by norm_num) (by norm_num)).mp
      (hs (subset_convexHull ℝ _ ⟨latticeChart (7,1) (-1,0) (-3,0),⟨(-3,0),by simp [shortPentagon],rfl⟩,rfl⟩))
    have p1 := (strip_membership a (3) 1 k 27 (latticeChart (7,1) (-1,0) (4,1))
      (by norm_num) (by norm_num)).mp
      (hs (subset_convexHull ℝ _ ⟨latticeChart (7,1) (-1,0) (4,1),⟨(4,1),by simp [shortPentagon],rfl⟩,rfl⟩))
    have p2 := (strip_membership a (3) 1 k 27 (latticeChart (7,1) (-1,0) (5,3))
      (by norm_num) (by norm_num)).mp
      (hs (subset_convexHull ℝ _ ⟨latticeChart (7,1) (-1,0) (5,3),⟨(5,3),by simp [shortPentagon],rfl⟩,rfl⟩))
    have p3 := (strip_membership a (3) 1 k 27 (latticeChart (7,1) (-1,0) (5,5))
      (by norm_num) (by norm_num)).mp
      (hs (subset_convexHull ℝ _ ⟨latticeChart (7,1) (-1,0) (5,5),⟨(5,5),by simp [shortPentagon],rfl⟩,rfl⟩))
    have p4 := (strip_membership a (3) 1 k 27 (latticeChart (7,1) (-1,0) (3,4))
      (by norm_num) (by norm_num)).mp
      (hs (subset_convexHull ℝ _ ⟨latticeChart (7,1) (-1,0) (3,4),⟨(3,4),by simp [shortPentagon],rfl⟩,rfl⟩))
    norm_num [latticeChart,idet] at p0 p1 p2 p3 p4
    omega
  · rcases hcase with ⟨rfl,rfl,rfl,rfl⟩
    have hM : m ≤ 1 := by omega
    have hs := strip_width_monotone _ _ _ _ 1 _ _ hm (by norm_num) hM hcover
    have p0 := (strip_membership a (-4) 1 k 29 (latticeChart (8,3) (-3,-1) (-3,0))
      (by norm_num) (by norm_num)).mp
      (hs (subset_convexHull ℝ _ ⟨latticeChart (8,3) (-3,-1) (-3,0),⟨(-3,0),by simp [shortPentagon],rfl⟩,rfl⟩))
    have p1 := (strip_membership a (-4) 1 k 29 (latticeChart (8,3) (-3,-1) (4,1))
      (by norm_num) (by norm_num)).mp
      (hs (subset_convexHull ℝ _ ⟨latticeChart (8,3) (-3,-1) (4,1),⟨(4,1),by simp [shortPentagon],rfl⟩,rfl⟩))
    have p2 := (strip_membership a (-4) 1 k 29 (latticeChart (8,3) (-3,-1) (5,3))
      (by norm_num) (by norm_num)).mp
      (hs (subset_convexHull ℝ _ ⟨latticeChart (8,3) (-3,-1) (5,3),⟨(5,3),by simp [shortPentagon],rfl⟩,rfl⟩))
    have p3 := (strip_membership a (-4) 1 k 29 (latticeChart (8,3) (-3,-1) (5,5))
      (by norm_num) (by norm_num)).mp
      (hs (subset_convexHull ℝ _ ⟨latticeChart (8,3) (-3,-1) (5,5),⟨(5,5),by simp [shortPentagon],rfl⟩,rfl⟩))
    have p4 := (strip_membership a (-4) 1 k 29 (latticeChart (8,3) (-3,-1) (3,4))
      (by norm_num) (by norm_num)).mp
      (hs (subset_convexHull ℝ _ ⟨latticeChart (8,3) (-3,-1) (3,4),⟨(3,4),by simp [shortPentagon],rfl⟩,rfl⟩))
    norm_num [latticeChart,idet] at p0 p1 p2 p3 p4
    omega
  · rcases hcase with ⟨rfl,rfl,rfl,rfl⟩
    have hM : m ≤ 1 := by omega
    have hs := strip_width_monotone _ _ _ _ 1 _ _ hm (by norm_num) hM hcover
    have p0 := (strip_membership a (-12) 1 k 29 (latticeChart (8,5) (3,2) (-3,0))
      (by norm_num) (by norm_num)).mp
      (hs (subset_convexHull ℝ _ ⟨latticeChart (8,5) (3,2) (-3,0),⟨(-3,0),by simp [shortPentagon],rfl⟩,rfl⟩))
    have p1 := (strip_membership a (-12) 1 k 29 (latticeChart (8,5) (3,2) (4,1))
      (by norm_num) (by norm_num)).mp
      (hs (subset_convexHull ℝ _ ⟨latticeChart (8,5) (3,2) (4,1),⟨(4,1),by simp [shortPentagon],rfl⟩,rfl⟩))
    have p2 := (strip_membership a (-12) 1 k 29 (latticeChart (8,5) (3,2) (5,3))
      (by norm_num) (by norm_num)).mp
      (hs (subset_convexHull ℝ _ ⟨latticeChart (8,5) (3,2) (5,3),⟨(5,3),by simp [shortPentagon],rfl⟩,rfl⟩))
    have p3 := (strip_membership a (-12) 1 k 29 (latticeChart (8,5) (3,2) (5,5))
      (by norm_num) (by norm_num)).mp
      (hs (subset_convexHull ℝ _ ⟨latticeChart (8,5) (3,2) (5,5),⟨(5,5),by simp [shortPentagon],rfl⟩,rfl⟩))
    have p4 := (strip_membership a (-12) 1 k 29 (latticeChart (8,5) (3,2) (3,4))
      (by norm_num) (by norm_num)).mp
      (hs (subset_convexHull ℝ _ ⟨latticeChart (8,5) (3,2) (3,4),⟨(3,4),by simp [shortPentagon],rfl⟩,rfl⟩))
    norm_num [latticeChart,idet] at p0 p1 p2 p3 p4
    omega

theorem bottom_origin_interval (S : Set ZPoint) (a b m l u : ℤ)
    (hbound : ∀ p ∈ S, p.2 = b → l ≤ p.1 ∧ p.1 ≤ u)
    (hl : ∃ p ∈ S, p.2 = b ∧ p.1 = l)
    (hu : ∃ p ∈ S, p.2 = b ∧ p.1 = u) :
    (∀ p ∈ S, p.2 = b → a ≤ p.1 ∧ p.1 ≤ a+m) ↔
    u-m ≤ a ∧ a ≤ l := by
  constructor
  · intro h
    obtain ⟨p,hp,hy,hx⟩ := hl
    obtain ⟨q,hq,hz,hw⟩ := hu
    have h1 := (h p hp hy).1
    have h2 := (h q hq hz).2
    rw [hx] at h1; rw [hw] at h2
    exact ⟨by linarith,h1⟩
  · rintro ⟨h1,h2⟩ p hp hy
    have h := hbound p hp hy
    exact ⟨h2.trans h.1,by linarith [h.2]⟩

/-- Changing the determinant-one complement is only a coordinate shear.
The actual height and lattice points do not move. -/
theorem complement_change_chart (d w p : ZPoint) (t : ℤ) :
    latticeChart d (basisShift d w t) p =
      ((latticeChart d w p).1-t*(latticeChart d w p).2,(latticeChart d w p).2) := by
  apply Prod.ext
  · simp [latticeChart,basisShift,idet]; ring
  · rfl

theorem complement_change_strip_membership (d w p : ZPoint) (t a b m k H : ℤ)
    (hm : 0 < m) (hH : 0 < H) :
    latticePt (latticeChart d w p) ∈
      para (latticePt (a,b)) (latticePt (m,0)) (latticePt (k,H)) ↔
    latticePt (latticeChart d (basisShift d w t) p) ∈
      para (latticePt (a-t*b,b)) (latticePt (m,0)) (latticePt (k-t*H,H)) := by
  rw [strip_membership _ _ _ _ _ _ hm hH,strip_membership _ _ _ _ _ _ hm hH,
    complement_change_chart]
  simp only
  constructor <;> rintro ⟨h1,h2,h3,h4⟩ <;>
    exact ⟨h1,h2,by nlinarith,by nlinarith⟩

#print axioms strip_bottom_membership
#print axioms strip_positive_row_shear_interval
#print axioms strip_endpoint_membership
#print axioms strip_endpoint_hull_iff
#print axioms fixed_origin_shear_iff
#print axioms fixed_origin_shear_between
#print axioms exact_shear_interval
#print axioms strip_width_monotone
#print axioms fixed_height_budget_iff
#print axioms fixed_height_offset_bound
#print axioms stress_shear_chart_exact
#print axioms stress_unique_fixed_shear
#print axioms short_pentagon_tight_enclosure
#print axioms short_pentagon_tight_height
#print axioms short_pair_charts_fail
#print axioms bottom_origin_interval
#print axioms complement_change_chart
#print axioms complement_change_strip_membership
end
end SignalY.LatticeParallelogram
