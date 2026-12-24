import LatticeParallelogramDirection

/-! Tight-height chord strips. The two original triangles give a geometric
lower bound; the exact difference between real and integral strip area is a
separate, nonnegative residue cost. -/
namespace SignalY.LatticeParallelogram
open MeasureTheory Set
open scoped ENNReal
noncomputable section

theorem triangle_det_witness (a b c x : Point) (hx : x ∈ triangle a b c) :
    ∃ t : ℝ, 0 ≤ t ∧ det2 (b-a) (x-a) = t*det2 (b-a) (c-a) := by
  obtain ⟨_,⟨z,hz,rfl⟩,rfl⟩ := hx
  refine ⟨z 1,hz.2.1,?_⟩
  rw [sideMap_apply]
  simp [det2,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem opposite_chord_triangles_null (a b c d : Point) (hy : b 1-a 1 ≠ 0)
    (hc : det2 (b-a) (c-a) ≤ 0) (hd : 0 ≤ det2 (b-a) (d-a)) :
    volume (triangle a b c ∩ triangle a b d) = 0 := by
  have hs : triangle a b c ∩ triangle a b d ⊆ affineImage (sideMap (b-a) 0) a univ := by
    intro x hx
    obtain ⟨s,hs,he⟩ := triangle_det_witness a b c x hx.1
    obtain ⟨t,ht,hf⟩ := triangle_det_witness a b d x hx.2
    have hzero : det2 (b-a) (x-a) = 0 := le_antisymm
      (by rw [he]; exact mul_nonpos_of_nonneg_of_nonpos hs hc)
      (by rw [hf]; exact mul_nonneg ht hd)
    let r := (x 1-a 1)/(b 1-a 1)
    have hr : r*(b 1-a 1) = x 1-a 1 := div_mul_cancel₀ _ hy
    refine ⟨sideMap (b-a) 0 ![r,0],⟨![r,0],mem_univ _,rfl⟩,?_⟩
    rw [sideMap_apply]
    funext i
    fin_cases i
    · simp [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      change a 0+r*(b 0-a 0) = x 0
      have hz : (b 0-a 0)*(x 1-a 1)-(b 1-a 1)*(x 0-a 0) = 0 := by
        simpa [det2,Pi.sub_apply] using hzero
      apply (mul_left_cancel₀ hy)
      calc
        (b 1-a 1)*(a 0+r*(b 0-a 0)) =
            (b 1-a 1)*a 0+(b 0-a 0)*(r*(b 1-a 1)) := by ring
        _ = (b 1-a 1)*x 0 := by rw [hr]; linarith
    · simp [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      change a 1+r*(b 1-a 1) = x 1
      linarith
  exact le_antisymm ((measure_mono hs).trans_eq (zero_det_image_volume _ _ _ _ (by simp [det2]))) bot_le

theorem chord_det_area_lower (F : Set Point) (a b c d : Point)
    (hf : Convex ℝ F) (hfinite : volume F ≠ ∞)
    (ha : a ∈ F) (hb : b ∈ F) (hcF : c ∈ F) (hdF : d ∈ F)
    (hy : b 1-a 1 ≠ 0)
    (hc : det2 (b-a) (c-a) ≤ 0) (hd : 0 ≤ det2 (b-a) (d-a)) :
    det2 (b-a) (d-a)-det2 (b-a) (c-a) ≤ 2*area F := by
  have hsub : triangle a b c ∪ triangle a b d ⊆ F :=
    union_subset (triangle_in_convex F a b c hf ha hb hcF)
      (triangle_in_convex F a b d hf ha hb hdF)
  have hsum := measure_union_add_inter (μ:=volume) (triangle a b c)
    (triangle_compact a b d).measurableSet
  rw [opposite_chord_triangles_null a b c d hy hc hd,add_zero] at hsum
  have hfinC : volume (triangle a b c) ≠ ∞ := (triangle_compact a b c).measure_ne_top
  have hfinD : volume (triangle a b d) ≠ ∞ := (triangle_compact a b d).measure_ne_top
  have htoreal := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_add hfinC hfinD] at htoreal
  change area (triangle a b c ∪ triangle a b d) =
    area (triangle a b c)+area (triangle a b d) at htoreal
  have hle : area (triangle a b c ∪ triangle a b d) ≤ area F :=
    ENNReal.toReal_mono hfinite (measure_mono hsub)
  rw [triangle_area,triangle_area,abs_of_nonpos hc,abs_of_nonneg hd] at htoreal
  linarith

def chordResidual (b k H : ℤ) (p : ZPoint) : ℤ := H*p.1-k*(p.2-b)

theorem chord_residual_det (a b k H : ℤ) (p : ZPoint) :
    idet (zsub (a+k,b+H) (a,b)) (zsub p (a,b)) =
      H*a-chordResidual b k H p := by
  simp [idet,zsub,chordResidual]; ring

theorem chord_residual_area_lower (S : Set ZPoint) (a b k H L U : ℤ)
    (hfin : S.Finite) (hH : 0 < H)
    (ha : (a,b) ∈ S) (hb : (a+k,b+H) ∈ S)
    (hrange : ∀ p ∈ S, L ≤ chordResidual b k H p ∧ chordResidual b k H p ≤ U)
    (hL : ∃ p ∈ S, chordResidual b k H p = L)
    (hU : ∃ p ∈ S, chordResidual b k H p = U) :
    ((U-L:ℤ):ℝ) ≤ 2*area (convexHull ℝ (latticePt '' S)) := by
  let F := convexHull ℝ (latticePt '' S)
  have hm : ∀ p ∈ S, latticePt p ∈ F := by
    intro p hp; exact subset_convexHull ℝ _ ⟨p,hp,rfl⟩
  have ha' := hrange (a,b) ha
  simp [chordResidual] at ha'
  obtain ⟨c,hc,hc'⟩ := hU
  obtain ⟨d,hd,hd'⟩ := hL
  have hf : (latticePt '' S).Finite := hfin.image latticePt
  have hfin' : volume F ≠ ∞ := (hf.isCompact_convexHull ℝ).measure_ne_top
  have hy : latticePt (a+k,b+H) 1-latticePt (a,b) 1 ≠ 0 := by
    have hh : (0:ℝ)<H := by exact_mod_cast hH
    simp [latticePt]; linarith
  have hdet (p : ZPoint) :
      det2 (latticePt (a+k,b+H)-latticePt (a,b)) (latticePt p-latticePt (a,b)) =
        ((H*a-chordResidual b k H p:ℤ):ℝ) := by
    rw [lattice_sub,lattice_sub,idet_cast]
    exact_mod_cast chord_residual_det a b k H p
  have hc0 : det2 (latticePt (a+k,b+H)-latticePt (a,b)) (latticePt c-latticePt (a,b)) ≤ 0 := by
    rw [hdet,hc']; exact_mod_cast (sub_nonpos.mpr ha'.2)
  have hd0 : 0 ≤ det2 (latticePt (a+k,b+H)-latticePt (a,b)) (latticePt d-latticePt (a,b)) := by
    rw [hdet,hd']; exact_mod_cast (sub_nonneg.mpr ha'.1)
  have hh := chord_det_area_lower F _ _ _ _ (convex_convexHull ℝ _) hfin'
    (hm _ ha) (hm _ hb) (hm _ hc) (hm _ hd) hy hc0 hd0
  rw [hdet,hdet,hc',hd'] at hh
  push_cast at hh ⊢
  linarith

def roundingLow (H L : ℤ) : ℤ := L-H*integerStripLow H L
def roundingHigh (H U : ℤ) : ℤ := H*integerStripHigh H U-U

theorem rounding_low_residue (H L : ℤ) :
    roundingLow H L = L % H := by
  unfold roundingLow integerStripLow
  have h := Int.emod_add_mul_ediv L H
  linarith

theorem rounding_high_residue (H U : ℤ) :
    roundingHigh H U = (-U) % H := by
  unfold roundingHigh integerStripHigh
  have h := Int.emod_add_mul_ediv (-U) H
  rw [mul_neg]
  linarith

theorem rounding_cost_bound (H L U : ℤ) (hH : 0 < H) :
    0 ≤ roundingLow H L+roundingHigh H U ∧
    roundingLow H L+roundingHigh H U ≤ 2*(H-1) := by
  rw [rounding_low_residue,rounding_high_residue]
  have h1 := Int.emod_nonneg L hH.ne'
  have h2 := Int.emod_nonneg (-U) hH.ne'
  have h3 := Int.emod_lt_of_pos L hH
  have h4 := Int.emod_lt_of_pos (-U) hH
  omega

theorem exact_strip_rounding_cost (H L U : ℤ) (hH : 0 < H) (hLU : L < U) :
    integerStripWidth H L U*H = U-L+roundingLow H L+roundingHigh H U := by
  have h1 := (strip_low_iff H L (integerStripLow H L) hH).mpr le_rfl
  have h2 := (strip_high_iff H U (integerStripHigh H U) hH).mpr le_rfl
  have hlt : integerStripLow H L < integerStripHigh H U := by
    by_contra hn
    have hm := mul_le_mul_of_nonneg_left (le_of_not_gt hn) hH.le
    linarith
  have hm : 1 ≤ integerStripHigh H U-integerStripLow H L := by omega
  unfold integerStripWidth
  rw [max_eq_right hm]
  unfold roundingLow roundingHigh
  ring

theorem chord_strip_additive_bound (S : Set ZPoint) (a b k H L U : ℤ)
    (hfin : S.Finite) (hH : 0 < H) (hLU : L < U)
    (ha : (a,b) ∈ S) (hb : (a+k,b+H) ∈ S)
    (hrows : ∀ p ∈ S, b ≤ p.2 ∧ p.2 ≤ b+H)
    (hrange : ∀ p ∈ S, L ≤ chordResidual b k H p ∧ chordResidual b k H p ≤ U)
    (hL : ∃ p ∈ S, chordResidual b k H p = L)
    (hU : ∃ p ∈ S, chordResidual b k H p = U) :
    ∃ o u v : ZPoint,
      convexHull ℝ (latticePt '' S) ⊆ para (latticePt o) (latticePt u) (latticePt v) ∧
      area (para (latticePt o) (latticePt u) (latticePt v)) ≤
        2*area (convexHull ℝ (latticePt '' S)) + (2*(H-1):ℤ) := by
  let m := integerStripWidth H L U
  have hm : 0 < m := lt_of_lt_of_le (by norm_num : (0:ℤ)<1) (le_max_left _ _)
  obtain ⟨x,hx⟩ := (strip_minimum_width S b k H L U m hm hH hrows hrange hL hU).mpr le_rfl
  refine ⟨(x,b),(m,0),(k,H),hx,?_⟩
  rw [strip_area x b m k H hm hH]
  have h1 := chord_residual_area_lower S a b k H L U hfin hH ha hb hrange hL hU
  have h2 := (rounding_cost_bound H L U hH).2
  have h3 := exact_strip_rounding_cost H L U hH hLU
  have h4 : m*H ≤ U-L+2*(H-1) := by dsimp [m]; linarith
  have h4r : ((m*H:ℤ):ℝ) ≤ ((U-L+2*(H-1):ℤ):ℝ) := by exact_mod_cast h4
  push_cast at h1 h4r ⊢
  linarith

/-- The sufficient direction-selection gate is true geometric slack covering
the exact residue cost, rather than a bound on rounded real corners. -/
theorem chord_strip_factor_two_of_slack (S : Set ZPoint) (b k H L U : ℤ)
    (hH : 0 < H) (hLU : L < U)
    (hrows : ∀ p ∈ S, b ≤ p.2 ∧ p.2 ≤ b+H)
    (hrange : ∀ p ∈ S, L ≤ chordResidual b k H p ∧ chordResidual b k H p ≤ U)
    (hL : ∃ p ∈ S, chordResidual b k H p = L)
    (hU : ∃ p ∈ S, chordResidual b k H p = U)
    (hslack : ((U-L+roundingLow H L+roundingHigh H U:ℤ):ℝ) ≤
      2*area (convexHull ℝ (latticePt '' S))) :
    ∃ o u v : ZPoint,
      convexHull ℝ (latticePt '' S) ⊆ para (latticePt o) (latticePt u) (latticePt v) ∧
      area (para (latticePt o) (latticePt u) (latticePt v)) ≤
        2*area (convexHull ℝ (latticePt '' S)) := by
  let m := integerStripWidth H L U
  have hm : 0 < m := lt_of_lt_of_le (by norm_num : (0:ℤ)<1) (le_max_left _ _)
  obtain ⟨x,hx⟩ := (strip_minimum_width S b k H L U m hm hH hrows hrange hL hU).mpr le_rfl
  refine ⟨(x,b),(m,0),(k,H),hx,?_⟩
  rw [strip_area x b m k H hm hH]
  have he : m*H = U-L+roundingLow H L+roundingHigh H U := exact_strip_rounding_cost H L U hH hLU
  rw [he]
  exact hslack

theorem chord_strip_factor_two_divisible (S : Set ZPoint) (a b k H L U : ℤ)
    (hfin : S.Finite) (hH : 0 < H) (hLU : L < U)
    (ha : (a,b) ∈ S) (hb : (a+k,b+H) ∈ S)
    (hrows : ∀ p ∈ S, b ≤ p.2 ∧ p.2 ≤ b+H)
    (hrange : ∀ p ∈ S, L ≤ chordResidual b k H p ∧ chordResidual b k H p ≤ U)
    (hL : ∃ p ∈ S, chordResidual b k H p = L)
    (hU : ∃ p ∈ S, chordResidual b k H p = U)
    (hdivL : H ∣ L) (hdivU : H ∣ U) :
    ∃ o u v : ZPoint,
      convexHull ℝ (latticePt '' S) ⊆ para (latticePt o) (latticePt u) (latticePt v) ∧
      area (para (latticePt o) (latticePt u) (latticePt v)) ≤
        2*area (convexHull ℝ (latticePt '' S)) := by
  apply chord_strip_factor_two_of_slack S b k H L U hH hLU hrows hrange hL hU
  rw [rounding_low_residue,rounding_high_residue,Int.emod_eq_zero_of_dvd hdivL,
    Int.emod_eq_zero_of_dvd (dvd_neg.mpr hdivU),add_zero,add_zero]
  exact chord_residual_area_lower S a b k H L U hfin hH ha hb hrange hL hU

theorem chord_strip_factor_two_iff (S : Set ZPoint) (b k H L U : ℤ)
    (hH : 0 < H) (hLU : L < U)
    (hrows : ∀ p ∈ S, b ≤ p.2 ∧ p.2 ≤ b+H)
    (hrange : ∀ p ∈ S, L ≤ chordResidual b k H p ∧ chordResidual b k H p ≤ U)
    (hL : ∃ p ∈ S, chordResidual b k H p = L)
    (hU : ∃ p ∈ S, chordResidual b k H p = U) :
    (∃ x m : ℤ, 0 < m ∧
      convexHull ℝ (latticePt '' S) ⊆
        para (latticePt (x,b)) (latticePt (m,0)) (latticePt (k,H)) ∧
      area (para (latticePt (x,b)) (latticePt (m,0)) (latticePt (k,H))) ≤
        2*area (convexHull ℝ (latticePt '' S))) ↔
    ((U-L+roundingLow H L+roundingHigh H U:ℤ):ℝ) ≤
      2*area (convexHull ℝ (latticePt '' S)) := by
  constructor
  · rintro ⟨x,m,hm,hx,ha⟩
    have hw := (strip_minimum_width S b k H L U m hm hH hrows hrange hL hU).mp ⟨x,hx⟩
    have he := exact_strip_rounding_cost H L U hH hLU
    rw [strip_area x b m k H hm hH] at ha
    have hh : U-L+roundingLow H L+roundingHigh H U ≤ m*H := by
      rw [← he]; exact mul_le_mul_of_nonneg_right hw hH.le
    exact (by exact_mod_cast hh : ((U-L+roundingLow H L+roundingHigh H U:ℤ):ℝ) ≤
      ((m*H:ℤ):ℝ)).trans ha
  · intro ha
    let m := integerStripWidth H L U
    have hm : 0 < m := lt_of_lt_of_le (by norm_num : (0:ℤ)<1) (le_max_left _ _)
    obtain ⟨x,hx⟩ := (strip_minimum_width S b k H L U m hm hH hrows hrange hL hU).mpr le_rfl
    refine ⟨x,m,hm,hx,?_⟩
    rw [strip_area x b m k H hm hH]
    have he : m*H = U-L+roundingLow H L+roundingHigh H U := exact_strip_rounding_cost H L U hH hLU
    rw [he]; exact ha

theorem chord_strip_height_one_factor_two (S : Set ZPoint) (a b k L U : ℤ)
    (hfin : S.Finite) (hLU : L < U)
    (ha : (a,b) ∈ S) (hb : (a+k,b+1) ∈ S)
    (hrows : ∀ p ∈ S, b ≤ p.2 ∧ p.2 ≤ b+1)
    (hrange : ∀ p ∈ S, L ≤ chordResidual b k 1 p ∧ chordResidual b k 1 p ≤ U)
    (hL : ∃ p ∈ S, chordResidual b k 1 p = L)
    (hU : ∃ p ∈ S, chordResidual b k 1 p = U) :
    ∃ o u v : ZPoint,
      convexHull ℝ (latticePt '' S) ⊆ para (latticePt o) (latticePt u) (latticePt v) ∧
      area (para (latticePt o) (latticePt u) (latticePt v)) ≤
        2*area (convexHull ℝ (latticePt '' S)) :=
  chord_strip_factor_two_divisible S a b k 1 L U hfin (by norm_num) hLU
    ha hb hrows hrange hL hU (one_dvd _) (one_dvd _)

#print axioms triangle_det_witness
#print axioms opposite_chord_triangles_null
#print axioms chord_det_area_lower
#print axioms chord_residual_det
#print axioms chord_residual_area_lower
#print axioms rounding_low_residue
#print axioms rounding_high_residue
#print axioms rounding_cost_bound
#print axioms exact_strip_rounding_cost
#print axioms chord_strip_additive_bound
#print axioms chord_strip_factor_two_of_slack
#print axioms chord_strip_factor_two_divisible
#print axioms chord_strip_factor_two_iff
#print axioms chord_strip_height_one_factor_two

end
end SignalY.LatticeParallelogram
