import LatticeParallelogramSupport
import Mathlib.Data.Int.GCD

/-! Unrestricted primitive directions: preserve the lattice and the determinant
budget and recover the optimal integer horizontal corners of each strip. -/
namespace SignalY.LatticeParallelogram
open MeasureTheory Set

theorem latticeChart_sub (d w p q : ZPoint) :
    latticeChart d w (zsub p q) =
      zsub (latticeChart d w p) (latticeChart d w q) := by
  apply Prod.ext <;> simp [latticeChart,zsub,idet] <;> ring

theorem latticeChart_membership (d w o u v p : ZPoint)
    (h : idet d w = 1) (hD : 0 < idet u v) :
    latticePt p ∈ para (latticePt o) (latticePt u) (latticePt v) ↔
      latticePt (latticeChart d w p) ∈
      para (latticePt (latticeChart d w o)) (latticePt (latticeChart d w u))
        (latticePt (latticeChart d w v)) := by
  have hd : 0 < idet (latticeChart d w u) (latticeChart d w v) := by
    rw [latticeChart_det d w u v h]; exact hD
  rw [integer_membership_iff _ _ _ _ hD,integer_membership_iff _ _ _ _ hd]
  simp only [← latticeChart_sub d w p o, latticeChart_det d w _ _ h]

theorem primitive_side_chart (u : ZPoint) (hu : u ≠ (0,0)) :
    ∃ d w : ZPoint, ∃ m : ℤ, 0 < m ∧ idet d w = 1 ∧
      latticeChart d w u = (m,0) := by
  rcases u with ⟨x,y⟩
  have hg : 0 < Int.gcd x y := by
    by_cases hx : x = 0
    · have hy : y ≠ 0 := by intro he; apply hu; simp [hx,he]
      exact Int.gcd_pos_of_ne_zero_right x hy
    · exact Int.gcd_pos_of_ne_zero_left y hx
  obtain ⟨a,b,hab,hx,hy⟩ := Int.exists_gcd_one hg
  let d : ZPoint := (a,b)
  let w : ZPoint := (-Int.gcdB a b, Int.gcdA a b)
  have hc : idet d w = 1 := by
    have hz := Int.gcd_eq_gcd_ab a b
    rw [hab] at hz
    norm_num at hz
    simp [d,w,idet]
    linarith
  refine ⟨d,w,(Int.gcd x y : ℤ),by exact_mod_cast hg,hc,?_⟩
  have hxy : (x,y) = ((Int.gcd x y : ℤ)*a,(Int.gcd x y : ℤ)*b) := by
    exact Prod.ext (by simpa [mul_comm] using hx) (by simpa [mul_comm] using hy)
  rw [hxy]
  apply Prod.ext
  · change idet (((Int.gcd x y : ℤ)*a),((Int.gcd x y : ℤ)*b)) w = _
    calc
      _ = (Int.gcd x y : ℤ)*idet d w := by simp [d,idet]; ring
      _ = _ := by rw [hc,mul_one]
  · change idet d (((Int.gcd x y : ℤ)*a),((Int.gcd x y : ℤ)*b)) = _
    simp [d,idet]; ring

theorem any_positive_enclosure_strip (o u v : ZPoint) (hD : 0 < idet u v) :
    ∃ d w : ZPoint, ∃ a b m k H : ℤ, idet d w = 1 ∧ 0 < m ∧ 0 < H ∧
      idet u v = m*H ∧
      (∀ p : ZPoint, latticePt p ∈ para (latticePt o) (latticePt u) (latticePt v) ↔
        latticePt (latticeChart d w p) ∈
          para (latticePt (a,b)) (latticePt (m,0)) (latticePt (k,H))) := by
  have hu : u ≠ (0,0) := by intro he; rw [he] at hD; simp [idet] at hD
  obtain ⟨d,w,m,hm,hd,hu'⟩ := primitive_side_chart u hu
  let q := latticeChart d w o
  let r := latticeChart d w v
  have hdet : idet u v = m*r.2 := by
    rw [← latticeChart_det d w u v hd,hu']; simp [idet,r]
  have hH : 0 < r.2 := by
    rw [hdet] at hD
    exact pos_of_mul_pos_right hD hm.le
  refine ⟨d,w,q.1,q.2,m,r.1,r.2,hd,hm,hH,hdet,?_⟩
  intro p
  simpa [q,r,hu'] using latticeChart_membership d w o u v p hd hD

theorem primitive_chart_coordinate_bound (d w u : ZPoint) (m : ℤ)
    (hd : idet d w = 1) (hm : 0 < m) (hu : latticeChart d w u = (m,0))
    (i : Fin 2) : |latticePt d i| ≤ |latticePt u i| := by
  have hrec := congrArg (recoverChart d w) hu
  rw [latticeChart_recover d w u hd] at hrec
  have h : u = (m*d.1,m*d.2) := by simpa [recoverChart] using hrec
  have hm' : (1:ℝ) ≤ (m:ℝ) := by exact_mod_cast (show (1:ℤ) ≤ m by omega)
  rw [h]
  fin_cases i <;> simp [latticePt,abs_mul,abs_of_nonneg (show (0:ℝ) ≤ (m:ℝ) by linarith)] <;>
    nlinarith [mul_le_mul_of_nonneg_right hm' (abs_nonneg (d.1:ℝ)),
      mul_le_mul_of_nonneg_right hm' (abs_nonneg (d.2:ℝ))]

theorem primitive_chart_search_bound (d w o u v : ZPoint) (m : ℤ)
    (hd : idet d w = 1) (hm : 0 < m) (hu : latticeChart d w u = (m,0))
    (a b c : Point) (K : ℝ)
    (hD : det2 (b-a) (c-a) ≠ 0)
    (ha : a ∈ para (latticePt o) (latticePt u) (latticePt v))
    (hb : b ∈ para (latticePt o) (latticePt u) (latticePt v))
    (hc : c ∈ para (latticePt o) (latticePt u) (latticePt v))
    (hK : |det2 (latticePt u) (latticePt v)| ≤ K) (i : Fin 2) :
    |latticePt d i| ≤ searchBound (b-a) (c-a) K i := by
  exact (primitive_chart_coordinate_bound d w u m hd hm hu i).trans
    (enclosure_side_bounds a b c (latticePt o) (latticePt u) (latticePt v) K hD ha hb hc hK i).1

def integerStripLow (H L : ℤ) : ℤ := L / H
def integerStripHigh (H U : ℤ) : ℤ := -((-U) / H)
def integerStripWidth (H L U : ℤ) : ℤ :=
  max 1 (integerStripHigh H U - integerStripLow H L)

theorem strip_low_iff (H L a : ℤ) (hH : 0 < H) :
    H*a ≤ L ↔ a ≤ integerStripLow H L := by
  unfold integerStripLow
  exact (by simpa [mul_comm] using (Int.le_ediv_iff_mul_le hH : a ≤ L / H ↔ a*H ≤ L).symm)

theorem strip_high_iff (H U c : ℤ) (hH : 0 < H) :
    U ≤ H*c ↔ integerStripHigh H U ≤ c := by
  unfold integerStripHigh
  have h : -c ≤ (-U)/H ↔ (-c)*H ≤ -U := Int.le_ediv_iff_mul_le hH
  rw [neg_mul] at h
  constructor
  · intro hc
    have h' : -c ≤ (-U)/H := h.mpr (by simpa [mul_comm] using neg_le_neg hc)
    linarith
  · intro hc
    have h' := h.mp (by linarith)
    linarith [show H*c = c*H by ring]

/-- L and U are attained residual extrema, not an assumed width bound. -/
theorem strip_minimum_width (S : Set ZPoint) (b k H L U m : ℤ)
    (hm : 0 < m) (hH : 0 < H)
    (hrows : ∀ p ∈ S, b ≤ p.2 ∧ p.2 ≤ b+H)
    (hrange : ∀ p ∈ S, L ≤ H*p.1-k*(p.2-b) ∧ H*p.1-k*(p.2-b) ≤ U)
    (hL : ∃ p ∈ S, H*p.1-k*(p.2-b) = L)
    (hU : ∃ p ∈ S, H*p.1-k*(p.2-b) = U) :
    (∃ a : ℤ, convexHull ℝ (latticePt '' S) ⊆
      para (latticePt (a,b)) (latticePt (m,0)) (latticePt (k,H))) ↔
      integerStripWidth H L U ≤ m := by
  constructor
  · rintro ⟨a,ha⟩
    have hs := (strip_hull_iff S a b m k H hm hH).mp ha
    obtain ⟨p,hp,he⟩ := hL
    obtain ⟨q,hq,hf⟩ := hU
    have hmin := (hs p hp).2.2.1
    have hmax := (hs q hq).2.2.2
    rw [he] at hmin
    rw [hf] at hmax
    have h1 := (strip_low_iff H L a hH).mp hmin
    have h2 := (strip_high_iff H U (a+m) hH).mp hmax
    unfold integerStripWidth
    exact max_le (by omega) (by linarith)
  · intro hwidth
    let a := integerStripLow H L
    have hs : H*a ≤ L := (strip_low_iff H L a hH).mpr le_rfl
    have hmax : U ≤ H*(a+m) := (strip_high_iff H U (a+m) hH).mpr (by
      have hh := le_trans (le_max_right 1 (integerStripHigh H U - integerStripLow H L)) hwidth
      dsimp [a]; linarith)
    refine ⟨a,(strip_hull_iff S a b m k H hm hH).mpr ?_⟩
    intro p hp
    exact ⟨(hrows p hp).1,(hrows p hp).2,hs.trans (hrange p hp).1,(hrange p hp).2.trans hmax⟩

theorem strip_optimal_budget (S : Set ZPoint) (b k H L U K : ℤ)
    (hH : 0 < H)
    (hrows : ∀ p ∈ S, b ≤ p.2 ∧ p.2 ≤ b+H)
    (hrange : ∀ p ∈ S, L ≤ H*p.1-k*(p.2-b) ∧ H*p.1-k*(p.2-b) ≤ U)
    (hL : ∃ p ∈ S, H*p.1-k*(p.2-b) = L)
    (hU : ∃ p ∈ S, H*p.1-k*(p.2-b) = U) :
    (∃ a m : ℤ, 0 < m ∧ m*H ≤ K ∧ convexHull ℝ (latticePt '' S) ⊆
      para (latticePt (a,b)) (latticePt (m,0)) (latticePt (k,H))) ↔
      integerStripWidth H L U * H ≤ K := by
  constructor
  · rintro ⟨a,m,hm,hK,hs⟩
    have hw := (strip_minimum_width S b k H L U m hm hH hrows hrange hL hU).mp ⟨a,hs⟩
    exact (mul_le_mul_of_nonneg_right hw hH.le).trans hK
  · intro hK
    let m := integerStripWidth H L U
    have hm : 0 < m := lt_of_lt_of_le (by norm_num : (0:ℤ)<1) (le_max_left _ _)
    obtain ⟨a,ha⟩ := (strip_minimum_width S b k H L U m hm hH hrows hrange hL hU).mpr le_rfl
    exact ⟨a,m,hm,hK,ha⟩

theorem strip_shear_budget (a b m k H K : ℤ) (p q : ZPoint)
    (hm : 0 < m) (hH : 0 < H) (hK : m*H ≤ K)
    (hp : latticePt p ∈ para (latticePt (a,b)) (latticePt (m,0)) (latticePt (k,H)))
    (hq : latticePt q ∈ para (latticePt (a,b)) (latticePt (m,0)) (latticePt (k,H)))
    (hy : 0 < q.2-p.2) :
    |k| * (q.2-p.2) ≤ K+H * |q.1-p.1| := by
  have hi := (integer_pair_bounds (a,b) (m,0) (k,H) q p (by simpa [idet] using mul_pos hm hH) hq hp).1
  simp only [idet,zsub,sub_zero,zero_mul] at hi
  calc
    |k| * (q.2-p.2) = |(q.2-p.2)*k| := by rw [abs_mul,abs_of_pos hy,mul_comm]
    _ = |(q.1-p.1)*H-((q.1-p.1)*H-(q.2-p.2)*k)| := by congr 1; ring
    _ ≤ |(q.1-p.1)*H| + |((q.1-p.1)*H-(q.2-p.2)*k)| := abs_sub _ _
    _ ≤ K+H * |q.1-p.1| := by rw [abs_mul,abs_of_pos hH]; linarith

theorem strip_height_budget (a b m k H K : ℤ) (p q : ZPoint)
    (hm : 0 < m) (hH : 0 < H) (hK : m*H ≤ K)
    (hp : latticePt p ∈ para (latticePt (a,b)) (latticePt (m,0)) (latticePt (k,H)))
    (hq : latticePt q ∈ para (latticePt (a,b)) (latticePt (m,0)) (latticePt (k,H))) :
    q.2-p.2 ≤ H ∧ H ≤ K ∧ q.2-H ≤ b ∧ b ≤ p.2 := by
  have hp' := (strip_membership a b m k H p hm hH).mp hp
  have hq' := (strip_membership a b m k H q hm hH).mp hq
  have hz : H ≤ m*H := by
    simpa using mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ m by omega) hH.le
  exact ⟨by linarith [hp'.1,hq'.2.1],hz.trans hK,by linarith [hq'.2.1],hp'.1⟩

theorem hexagon_improved_witness :
    convexHull ℝ (latticePt '' (↑sixPoints : Set ZPoint)) ⊆
      para (latticePt (-5,5)) (latticePt (3,-9)) (latticePt (9,0)) := by
  apply (lattice_hull_membership_iff _ _ _ _ (by norm_num [idet])).2
  intro p hp
  change p ∈ sixPoints at hp
  simp only [sixPoints,Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [idet,zsub]

theorem hexagon_improved_area :
    area (para (latticePt (-5,5)) (latticePt (3,-9)) (latticePt (9,0))) = 81 := by
  rw [exact_para_area,idet_cast]
  norm_num [idet]

#print axioms latticeChart_sub
#print axioms latticeChart_membership
#print axioms primitive_side_chart
#print axioms any_positive_enclosure_strip
#print axioms primitive_chart_coordinate_bound
#print axioms primitive_chart_search_bound
#print axioms strip_low_iff
#print axioms strip_high_iff
#print axioms strip_minimum_width
#print axioms strip_optimal_budget
#print axioms strip_shear_budget
#print axioms strip_height_budget
#print axioms hexagon_improved_witness
#print axioms hexagon_improved_area
end SignalY.LatticeParallelogram
