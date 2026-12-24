import LatticeParallelogramShear
import Mathlib.Algebra.Order.Floor.Ring

/-! Final exact reduction of the unrestricted lattice-parallelogram question.
The two endpoint coordinates can vary freely. Neither an original edge,
an original vertex pair, an original chord, nor the minimum possible
height is imposed by the equivalence. -/
namespace SignalY.LatticeParallelogram
open MeasureTheory Set
open scoped ENNReal
noncomputable section

def canonicalComplement (d : ZPoint) : ZPoint :=
  (-Int.gcdB d.1 d.2,Int.gcdA d.1 d.2)

theorem canonical_complement_det (d : ZPoint) :
    idet d (canonicalComplement d) = (Int.gcd d.1 d.2 : ℤ) := by
  rw [Int.gcd_eq_gcd_ab]
  simp [idet,canonicalComplement]

theorem canonical_complement_of_witness (d w : ZPoint) (h : idet d w = 1) :
    idet d (canonicalComplement d) = 1 := by
  rw [canonical_complement_det]
  have hx := Int.gcd_dvd_left d.1 d.2
  have hy := Int.gcd_dvd_right d.1 d.2
  have hdiv : (Int.gcd d.1 d.2 : ℤ) ∣ idet d w := by
    unfold idet
    exact dvd_sub (dvd_mul_of_dvd_left hx _) (dvd_mul_of_dvd_left hy _)
  rw [h] at hdiv
  have hg : Int.gcd d.1 d.2 ∣ (1:ℕ) := Int.natCast_dvd_natCast.mp (by simpa using hdiv)
  exact_mod_cast Nat.dvd_one.mp hg

theorem canonical_primitive_side (u : ZPoint) (hu : u ≠ (0,0)) :
    ∃ d : ZPoint, ∃ m : ℤ, 0 < m ∧ idet d (canonicalComplement d) = 1 ∧
      latticeChart d (canonicalComplement d) u = (m,0) := by
  obtain ⟨d,w,m,hm,hd,hchart⟩ := primitive_side_chart u hu
  let w₀ := canonicalComplement d
  have hw₀ : idet d w₀ = 1 := canonical_complement_of_witness d w hd
  have hshift := basisShift_recover d w₀ w hw₀ hd
  rw [← hshift,complement_change_chart] at hchart
  have hzero := congrArg Prod.snd hchart
  have hfirst := congrArg Prod.fst hchart
  change (latticeChart d w₀ u).2 = 0 at hzero
  change (latticeChart d w₀ u).1-idet w w₀*(latticeChart d w₀ u).2 = m at hfirst
  rw [hzero,mul_zero,sub_zero] at hfirst
  exact ⟨d,m,hm,hw₀,Prod.ext hfirst hzero⟩

def positiveEnclosureAt (S : Set ZPoint) (K : ℤ) : Prop :=
  ∃ o u v : ZPoint, 0 < idet u v ∧ idet u v ≤ K ∧
    convexHull ℝ (latticePt '' S) ⊆ para (latticePt o) (latticePt u) (latticePt v)

/-- All the variables here are integers. The selected height need not be
the minimum height of the chart. -/
def endpointGate (S : Set ZPoint) (K : ℤ) (d : ZPoint) (a c b H : ℤ) : Prop :=
  idet d (canonicalComplement d) = 1 ∧ 0 < H ∧ H ≤ K ∧
    ∀ p ∈ S,
      let q := latticeChart d (canonicalComplement d) p
      b ≤ q.2 ∧ q.2 ≤ b+H ∧
      H*(q.1-K/H) ≤ (H-(q.2-b))*a+(q.2-b)*c ∧
      (H-(q.2-b))*a+(q.2-b)*c ≤ H*q.1

theorem positive_enclosure_endpoint_parameters (S : Set ZPoint) (K : ℤ)
    (o u v : ZPoint) (hD : 0 < idet u v) (hK : idet u v ≤ K)
    (hs : convexHull ℝ (latticePt '' S) ⊆
      para (latticePt o) (latticePt u) (latticePt v)) :
    ∃ d : ZPoint, ∃ a c b H m : ℤ,
      0 < m ∧ latticeChart d (canonicalComplement d) u = (m,0) ∧
      endpointGate S K d a c b H := by
  have hu : u ≠ (0,0) := by intro he; rw [he] at hD; simp [idet] at hD
  obtain ⟨d,m,hm,hd,hu'⟩ := canonical_primitive_side u hu
  let w := canonicalComplement d
  let q := latticeChart d w o
  let r := latticeChart d w v
  have hdet : idet u v = m*r.2 := by
    rw [← latticeChart_det d w u v hd,hu']; simp [idet,r]
  have hH : 0 < r.2 := by
    rw [hdet] at hD
    exact pos_of_mul_pos_right hD hm.le
  have hbudget : m*r.2 ≤ K := by rwa [hdet] at hK
  have hle : r.2 ≤ m*r.2 := by
    simpa using mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ m by omega) hH.le
  have hHK : r.2 ≤ K := hle.trans hbudget
  have hwidth : m ≤ K/r.2 := (Int.le_ediv_iff_mul_le hH).mpr hbudget
  refine ⟨d,q.1,q.1+r.1,q.2,r.2,m,hm,hu',hd,hH,hHK,?_⟩
  intro p hp
  have hp' := (latticeChart_membership d w o u v p hd hD).mp
    (hs (subset_convexHull ℝ _ ⟨p,hp,rfl⟩))
  rw [hu'] at hp'
  have hpoint := (strip_membership q.1 q.2 m r.1 r.2
    (latticeChart d w p) hm hH).mp (by simpa [q,r] using hp')
  change q.2 ≤ (latticeChart d w p).2 ∧
    (latticeChart d w p).2 ≤ q.2+r.2 ∧
    r.2*((latticeChart d w p).1-K/r.2) ≤
      (r.2-((latticeChart d w p).2-q.2))*q.1+((latticeChart d w p).2-q.2)*(q.1+r.1) ∧
    (r.2-((latticeChart d w p).2-q.2))*q.1+((latticeChart d w p).2-q.2)*(q.1+r.1) ≤
      r.2*(latticeChart d w p).1
  have hmul := mul_le_mul_of_nonneg_left hwidth hH.le
  exact ⟨hpoint.1,hpoint.2.1,by nlinarith [hpoint.2.2.2],by nlinarith [hpoint.2.2.1]⟩

theorem endpoint_gate_recovers_enclosure (S : Set ZPoint) (K : ℤ) (d : ZPoint)
    (a c b H : ℤ) (h : endpointGate S K d a c b H) :
    positiveEnclosureAt S K := by
  obtain ⟨hd,hH,hHK,hs⟩ := h
  let w := canonicalComplement d
  let m := K/H
  have hm : 0 < m := by
    have hM : 1 ≤ K/H := (Int.le_ediv_iff_mul_le hH).mpr (by simpa using hHK)
    exact lt_of_lt_of_le (by norm_num) hM
  let o := recoverChart d w (a,b)
  let u := recoverChart d w (m,0)
  let v := recoverChart d w (c-a,H)
  have ho' : latticeChart d w o = (a,b) := recover_latticeChart d w _ hd
  have hu' : latticeChart d w u = (m,0) := recover_latticeChart d w _ hd
  have hv' : latticeChart d w v = (c-a,H) := recover_latticeChart d w _ hd
  have he : idet u v = m*H := by
    rw [← latticeChart_det d w u v hd,hu',hv']; simp [idet]
  have hD : 0 < idet u v := by rw [he]; exact mul_pos hm hH
  have hK : idet u v ≤ K := by
    rw [he]; exact (Int.le_ediv_iff_mul_le hH).mp (le_refl (K/H))
  refine ⟨o,u,v,hD,hK,?_⟩
  apply convexHull_min _ (para_convex _ _ _)
  rintro _ ⟨p,hp,rfl⟩
  apply (latticeChart_membership d w o u v p hd hD).mpr
  rw [ho',hu',hv']
  exact (strip_endpoint_membership a c b m H (latticeChart d w p) hm hH).mpr (hs p hp)

theorem positive_enclosure_iff_endpoint_gate (S : Set ZPoint) (K : ℤ) :
    positiveEnclosureAt S K ↔ ∃ d : ZPoint, ∃ a c b H : ℤ, endpointGate S K d a c b H := by
  constructor
  · rintro ⟨o,u,v,hD,hK,hs⟩
    obtain ⟨d,a,c,b,H,m,hm,hu,hgate⟩ :=
      positive_enclosure_endpoint_parameters S K o u v hD hK hs
    exact ⟨d,a,c,b,H,hgate⟩
  · rintro ⟨d,a,c,b,H,hgate⟩
    exact endpoint_gate_recovers_enclosure S K d a c b H hgate

/-- The finite direction bound uses three original independent anchors,
not a restriction to edges or vertex-pair directions. -/
theorem positive_enclosure_iff_bounded_endpoint_gate (S : Set ZPoint) (K : ℤ)
    (p q r : ZPoint) (hp : p ∈ S) (hq : q ∈ S) (hr : r ∈ S)
    (htri : det2 (latticePt q-latticePt p) (latticePt r-latticePt p) ≠ 0) :
    positiveEnclosureAt S K ↔
      ∃ d : ZPoint, ∃ a c b H : ℤ,
        endpointGate S K d a c b H ∧
        ∀ i : Fin 2, |latticePt d i| ≤
          searchBound (latticePt q-latticePt p) (latticePt r-latticePt p) K i := by
  constructor
  · rintro ⟨o,u,v,hD,hK,hs⟩
    obtain ⟨d,a,c,b,H,m,hm,hu,hgate⟩ :=
      positive_enclosure_endpoint_parameters S K o u v hD hK hs
    have hD' : 0 < det2 (latticePt u) (latticePt v) := by
      rw [idet_cast]; exact_mod_cast hD
    have hK' : |det2 (latticePt u) (latticePt v)| ≤ (K:ℝ) := by
      rw [abs_of_pos hD',idet_cast]; exact_mod_cast hK
    refine ⟨d,a,c,b,H,hgate,?_⟩
    intro i
    exact primitive_chart_search_bound d (canonicalComplement d) o u v m
      hgate.1 hm hu (latticePt p) (latticePt q) (latticePt r) K htri
      (hs (subset_convexHull ℝ _ ⟨p,hp,rfl⟩))
      (hs (subset_convexHull ℝ _ ⟨q,hq,rfl⟩))
      (hs (subset_convexHull ℝ _ ⟨r,hr,rfl⟩)) hK' i
  · rintro ⟨d,a,c,b,H,hgate,_⟩
    exact endpoint_gate_recovers_enclosure S K d a c b H hgate

theorem endpoint_direction_bound (S : Set ZPoint) (K : ℤ) (d : ZPoint)
    (a c b H : ℤ) (h : endpointGate S K d a c b H)
    (p q r : ZPoint) (hp : p ∈ S) (hq : q ∈ S) (hr : r ∈ S)
    (htri : det2 (latticePt q-latticePt p) (latticePt r-latticePt p) ≠ 0)
    (i : Fin 2) :
    |latticePt d i| ≤ searchBound (latticePt q-latticePt p) (latticePt r-latticePt p) K i := by
  obtain ⟨hd,hH,hHK,hs⟩ := h
  let w := canonicalComplement d
  let m := K/H
  have hm : 0 < m := by
    have hM : 1 ≤ K/H := (Int.le_ediv_iff_mul_le hH).mpr (by simpa using hHK)
    exact lt_of_lt_of_le (by norm_num) hM
  let o := recoverChart d w (a,b)
  let u := recoverChart d w (m,0)
  let v := recoverChart d w (c-a,H)
  have ho' : latticeChart d w o = (a,b) := recover_latticeChart d w _ hd
  have hu' : latticeChart d w u = (m,0) := recover_latticeChart d w _ hd
  have hv' : latticeChart d w v = (c-a,H) := recover_latticeChart d w _ hd
  have he : idet u v = m*H := by
    rw [← latticeChart_det d w u v hd,hu',hv']; simp [idet]
  have hD : 0 < idet u v := by rw [he]; exact mul_pos hm hH
  have hmem (x : ZPoint) (hx : x ∈ S) :
      latticePt x ∈ para (latticePt o) (latticePt u) (latticePt v) := by
    apply (latticeChart_membership d w o u v x hd hD).mpr
    rw [ho',hu',hv']
    exact (strip_endpoint_membership a c b m H (latticeChart d w x) hm hH).mpr (hs x hx)
  have hK : idet u v ≤ K := by
    rw [he]; exact (Int.le_ediv_iff_mul_le hH).mp (le_refl (K/H))
  have hD' : 0 < (idet u v:ℝ) := by exact_mod_cast hD
  have hKr : |det2 (latticePt u) (latticePt v)| ≤ (K:ℝ) := by
    rw [idet_cast,abs_of_pos hD']; exact_mod_cast hK
  exact primitive_chart_search_bound d w o u v m hd hm hu'
    (latticePt p) (latticePt q) (latticePt r) K htri
    (hmem p hp) (hmem q hq) (hmem r hr) hKr i

theorem endpoint_directions_finite (S : Set ZPoint) (K : ℤ)
    (p q r : ZPoint) (hp : p ∈ S) (hq : q ∈ S) (hr : r ∈ S)
    (htri : det2 (latticePt q-latticePt p) (latticePt r-latticePt p) ≠ 0) :
    {d : ZPoint | ∃ a c b H : ℤ, endpointGate S K d a c b H}.Finite := by
  let M := searchBound (latticePt q-latticePt p) (latticePt r-latticePt p) (K:ℝ)
  obtain ⟨N,hN⟩ := exists_nat_gt (|M 0|+|M 1|+1)
  have hM : ∀ i : Fin 2, M i ≤ (N:ℝ) := by
    intro i
    fin_cases i
    · change M 0 ≤ (N:ℝ)
      linarith [le_abs_self (M 0),abs_nonneg (M 1)]
    · change M 1 ≤ (N:ℝ)
      linarith [le_abs_self (M 1),abs_nonneg (M 0)]
  apply (latticeBox_finite N).subset
  rintro d ⟨a,c,b,H,h⟩
  exact latticeBox_of_coordinate_bound d N (fun i =>
    (endpoint_direction_bound S K d a c b H h p q r hp hq hr htri i).trans (hM i))

/-- For a full-dimensional hull, the integer budget is exactly the floor
of the real area budget; reversing orientation does not change enclosure. -/
theorem real_budget_iff_endpoint_gate (S : Set ZPoint) (R : ℝ)
    (hi : (interior (convexHull ℝ (latticePt '' S))).Nonempty) :
    (∃ o u v : ZPoint,
      convexHull ℝ (latticePt '' S) ⊆ para (latticePt o) (latticePt u) (latticePt v) ∧
      area (para (latticePt o) (latticePt u) (latticePt v)) ≤ R) ↔
    ∃ d : ZPoint, ∃ a c b H : ℤ, endpointGate S ⌊R⌋ d a c b H := by
  rw [← positive_enclosure_iff_endpoint_gate]
  constructor
  · rintro ⟨o,u,v,hs,harea⟩
    have hD : idet u v ≠ 0 := by
      intro hz
      have hz' : det2 (latticePt u) (latticePt v) = 0 := by rw [idet_cast,hz]; norm_num
      have hzero : volume (para (latticePt o) (latticePt u) (latticePt v)) = 0 := by
        rw [para_square]; exact zero_det_image_volume _ _ _ _ hz'
      have hp := Measure.measure_pos_of_nonempty_interior volume hi
      exact (not_le_of_gt hp) ((measure_mono hs).trans_eq hzero)
    have hbound : |idet u v| ≤ ⌊R⌋ := by
      rw [exact_para_area,idet_cast,← Int.cast_abs] at harea
      exact Int.le_floor.mpr harea
    rcases lt_or_gt_of_ne hD with hn|hp
    · have he : idet v u = -idet u v := by simp [idet]; ring
      refine ⟨o,v,u,by rw [he]; linarith,?_,?_⟩
      · rw [he]; rwa [abs_of_neg hn] at hbound
      · rwa [← para_swap_sides (latticePt o) (latticePt u) (latticePt v)]
    · exact ⟨o,u,v,hp,by rwa [abs_of_pos hp] at hbound,hs⟩
  · rintro ⟨o,u,v,hD,hK,hs⟩
    refine ⟨o,u,v,hs,?_⟩
    have hr : ((idet u v:ℤ):ℝ) ≤ R := Int.le_floor.mp hK
    have hD' : 0 < (idet u v:ℝ) := by exact_mod_cast hD
    rw [exact_para_area,idet_cast,abs_of_pos hD']
    exact hr

theorem factor_two_iff_endpoint_gate (S : Set ZPoint)
    (hi : (interior (convexHull ℝ (latticePt '' S))).Nonempty) :
    (∃ o u v : ZPoint,
      convexHull ℝ (latticePt '' S) ⊆ para (latticePt o) (latticePt u) (latticePt v) ∧
      area (para (latticePt o) (latticePt u) (latticePt v)) ≤
        2*area (convexHull ℝ (latticePt '' S))) ↔
    ∃ d : ZPoint, ∃ a c b H : ℤ,
      endpointGate S ⌊2*area (convexHull ℝ (latticePt '' S))⌋ d a c b H :=
  real_budget_iff_endpoint_gate S _ hi

#print axioms canonical_complement_det
#print axioms canonical_complement_of_witness
#print axioms canonical_primitive_side
#print axioms positive_enclosure_endpoint_parameters
#print axioms endpoint_gate_recovers_enclosure
#print axioms positive_enclosure_iff_endpoint_gate
#print axioms positive_enclosure_iff_bounded_endpoint_gate
#print axioms endpoint_direction_bound
#print axioms endpoint_directions_finite
#print axioms real_budget_iff_endpoint_gate
#print axioms factor_two_iff_endpoint_gate
end
end SignalY.LatticeParallelogram
