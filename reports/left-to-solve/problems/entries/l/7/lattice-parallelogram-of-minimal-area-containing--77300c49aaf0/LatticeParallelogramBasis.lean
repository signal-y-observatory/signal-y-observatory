import LatticeParallelogramSection

/-! A determinant-one complement is an affine integer line, not a free
two-dimensional direction search. Width feasibility is an exact intersection
of one-dimensional integer intervals; the residue gate is still necessary. -/
namespace SignalY.LatticeParallelogram
open MeasureTheory Set

def basisShift (d w : ZPoint) (t : ℤ) : ZPoint :=
  (w.1+t*d.1,w.2+t*d.2)

theorem basisShift_det (d w : ZPoint) (t : ℤ) :
    idet d (basisShift d w t) = idet d w := by
  simp [idet,basisShift]; ring

theorem basisShift_reading (d w z : ZPoint) (t : ℤ) :
    idet (basisShift d w t) z = idet w z+t*idet d z := by
  simp [idet,basisShift]; ring

theorem basisShift_parameter (d w : ZPoint) (t : ℤ) (h : idet d w = 1) :
    idet (basisShift d w t) w = t := by
  rw [basisShift_reading,show idet w w = 0 by simp [idet,mul_comm],h]
  ring

theorem basisShift_recover (d w v : ZPoint) (h : idet d w = 1) (hv : idet d v = 1) :
    basisShift d w (idet v w) = v := by
  have hr := latticeChart_recover d w v h
  change recoverChart d w (idet v w,idet d v) = v at hr
  rw [hv] at hr
  simpa [recoverChart,basisShift,add_comm] using hr

theorem basisShift_iff (d w v : ZPoint) (h : idet d w = 1) :
    idet d v = 1 ↔ ∃ t : ℤ, basisShift d w t = v := by
  constructor
  · intro hv; exact ⟨idet v w,basisShift_recover d w v h hv⟩
  · rintro ⟨t,rfl⟩; rwa [basisShift_det]

theorem basisShift_unique (d w : ZPoint) (s t : ℤ) (h : idet d w = 1)
    (he : basisShift d w s = basisShift d w t) : s = t := by
  have q := congrArg (fun v => idet v w) he
  simpa [basisShift_parameter d w s h,basisShift_parameter d w t h] using q

/-- Necessary height bound, stated on actual original displacement pairs. -/
def directionGate (S : Set ZPoint) (K : ℤ) (d : ZPoint) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, |idet d (zsub p q)| ≤ K

theorem directionGate_of_rows (S : Set ZPoint) (d w : ZPoint) (b H K : ℤ)
    (hHK : H ≤ K)
    (hrows : ∀ p ∈ S, b ≤ (latticeChart d w p).2 ∧
      (latticeChart d w p).2 ≤ b+H) :
    directionGate S K d := by
  intro p hp q hq
  have h1 := hrows p hp
  have h2 := hrows q hq
  change b ≤ idet d p ∧ idet d p ≤ b+H at h1
  change b ≤ idet d q ∧ idet d q ≤ b+H at h2
  rw [idet_sub_right]
  exact abs_le.mpr ⟨by linarith [h1.1,h2.2],by linarith [h1.2,h2.1]⟩

theorem basisShift_gate_iff (S : Set ZPoint) (d w : ZPoint) (K t : ℤ) :
    directionGate S K (basisShift d w t) ↔
    ∀ p ∈ S, ∀ q ∈ S, |idet w (zsub p q)+t*idet d (zsub p q)| ≤ K := by
  unfold directionGate
  simp only [basisShift_reading]

theorem positive_slope_interval (A B K t : ℤ) (hB : 0 < B) :
    |A+t*B| ≤ K ↔
      integerStripHigh B (-K-A) ≤ t ∧ t ≤ integerStripLow B (K-A) := by
  rw [abs_le,← strip_high_iff B (-K-A) t hB,← strip_low_iff B (K-A) t hB]
  constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith [show B*t = t*B by ring]

theorem negative_slope_interval (A B K t : ℤ) (hB : B < 0) :
    |A+t*B| ≤ K ↔
      integerStripHigh (-B) (-K+A) ≤ t ∧ t ≤ integerStripLow (-B) (K+A) := by
  have hb' : 0 < -B := by linarith
  have h := positive_slope_interval (-A) (-B) K t hb'
  rw [show -A+t*(-B) = -(A+t*B) by ring,abs_neg] at h
  simpa [sub_neg_eq_add] using h

theorem zero_slope_gate (A K t : ℤ) :
    |A+t*0| ≤ K ↔ |A| ≤ K := by simp

/-- The sublevel of a single affine determinant reading has no holes. -/
theorem affine_reading_between (A B K s t u : ℤ)
    (hst : s ≤ t) (htu : t ≤ u)
    (hs : |A+s*B| ≤ K) (hu : |A+u*B| ≤ K) :
    |A+t*B| ≤ K := by
  have hs' := abs_le.mp hs
  have hu' := abs_le.mp hu
  by_cases hB : 0 ≤ B
  · have h1 := mul_le_mul_of_nonneg_right hst hB
    have h2 := mul_le_mul_of_nonneg_right htu hB
    exact abs_le.mpr ⟨by linarith [hs'.1],by linarith [hu'.2]⟩
  · have hn : B ≤ 0 := le_of_not_ge hB
    have h1 := mul_le_mul_of_nonpos_right hst hn
    have h2 := mul_le_mul_of_nonpos_right htu hn
    exact abs_le.mpr ⟨by linarith [hu'.1],by linarith [hs'.2]⟩

theorem basisShift_gate_between (S : Set ZPoint) (d w : ZPoint) (K s t u : ℤ)
    (hst : s ≤ t) (htu : t ≤ u)
    (hs : directionGate S K (basisShift d w s))
    (hu : directionGate S K (basisShift d w u)) :
    directionGate S K (basisShift d w t) := by
  rw [basisShift_gate_iff] at hs hu ⊢
  intro p hp q hq
  exact affine_reading_between _ _ _ _ _ _ hst htu (hs p hp q hq) (hu p hp q hq)

theorem affine_reading_discrete_convex (A B t : ℤ) :
    2*|A+t*B| ≤ |A+(t-1)*B|+|A+(t+1)*B| := by
  have h := abs_add_le (A+(t-1)*B) (A+(t+1)*B)
  rw [show A+(t-1)*B+(A+(t+1)*B) = 2*(A+t*B) by ring,abs_mul] at h
  norm_num at h
  exact h

/-- Taking the attained maximum of pair readings preserves discrete convexity.
This is the local basis-reduction width comparison. -/
theorem basisShift_width_discrete_convex (S : Set ZPoint) (d w : ZPoint)
    (t Wleft Wmid Wright : ℤ)
    (hl : directionGate S Wleft (basisShift d w (t-1)))
    (hr : directionGate S Wright (basisShift d w (t+1)))
    (ha : ∃ p ∈ S, ∃ q ∈ S, |idet (basisShift d w t) (zsub p q)| = Wmid) :
    2*Wmid ≤ Wleft+Wright := by
  obtain ⟨p,hp,q,hq,he⟩ := ha
  rw [basisShift_gate_iff] at hl hr
  rw [basisShift_reading] at he
  rw [← he]
  exact (affine_reading_discrete_convex _ _ _).trans (add_le_add (hl p hp q hq) (hr p hp q hq))

/-- The old pentagon's recovered non-pair direction lies exactly two
unit basis shifts from the width minimizer in the horizontal family. -/
theorem pentagon_recovered_basis_direction :
    basisShift (1,0) (0,1) (-1) = (-1,1) ∧
    basisShift (1,0) (0,1) 1 = (1,1) ∧
    idet (1,0) (basisShift (1,0) (0,1) (-1)) = 1 := by
  norm_num [basisShift,idet]

theorem pentagon_minimum_chart_height :
    directionGate testPentagon 11 (basisShift (1,0) (0,1) 1) ∧
      ∀ t : ℤ, ¬ directionGate testPentagon 10 (basisShift (1,0) (0,1) t) := by
  constructor
  · intro p hp q hq
    simp only [testPentagon,Set.mem_insert_iff,Set.mem_singleton_iff] at hp hq
    rcases hp with rfl|rfl|rfl|rfl|rfl <;> rcases hq with rfl|rfl|rfl|rfl|rfl <;>
      norm_num [basisShift,idet,zsub]
  · intro t ht
    have h1 := ht (1,-6) (by simp [testPentagon]) (5,9) (by simp [testPentagon])
    have h2 := ht (-9,-7) (by simp [testPentagon]) (5,9) (by simp [testPentagon])
    simp only [basisShift,idet,zsub] at h1 h2
    norm_num at h1 h2
    have h1' := abs_le.mp h1
    have h2' := abs_le.mp h2
    omega

theorem pentagon_chart_budgets :
    integerStripWidth 11 (-212) (-65)*11 = 165 ∧
    integerStripWidth 14 (-20) 126*14 = 154 ∧
    integerStripWidth 30 210 356*30 = 150 := by
  norm_num [integerStripWidth,integerStripLow,integerStripHigh]

def narrowPentagonChart : Set ZPoint :=
  {(-7,2),(-7,-1),(-6,-7),(5,1),(9,4)}

theorem narrow_pentagon_chart_exact :
    latticeChart (1,1) (-1,0) '' testPentagon = narrowPentagonChart := by
  ext q
  constructor
  · rintro ⟨p,hp,rfl⟩
    simp only [testPentagon,Set.mem_insert_iff,Set.mem_singleton_iff] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl <;> norm_num [narrowPentagonChart,latticeChart,idet]
  · intro hq
    simp only [narrowPentagonChart,Set.mem_insert_iff,Set.mem_singleton_iff] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl
    · exact ⟨(-9,-7),by simp [testPentagon],by norm_num [latticeChart,idet]⟩
    · exact ⟨(-6,-7),by simp [testPentagon],by norm_num [latticeChart,idet]⟩
    · exact ⟨(1,-6),by simp [testPentagon],by norm_num [latticeChart,idet]⟩
    · exact ⟨(4,5),by simp [testPentagon],by norm_num [latticeChart,idet]⟩
    · exact ⟨(5,9),by simp [testPentagon],by norm_num [latticeChart,idet]⟩

theorem narrow_pentagon_tight_chord_fails :
    ¬ ∃ a m : ℤ, 0 < m ∧ m*11 ≤ 150 ∧
      convexHull ℝ (latticePt '' narrowPentagonChart) ⊆
        para (latticePt (a,-7)) (latticePt (m,0)) (latticePt (15,11)) := by
  intro h
  have hrows : ∀ p ∈ narrowPentagonChart, -7 ≤ p.2 ∧ p.2 ≤ -7+11 := by
    intro p hp
    simp only [narrowPentagonChart,Set.mem_insert_iff,Set.mem_singleton_iff] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl <;> norm_num
  have hrange : ∀ p ∈ narrowPentagonChart,
      -212 ≤ 11*p.1-15*(p.2-(-7)) ∧ 11*p.1-15*(p.2-(-7)) ≤ -65 := by
    intro p hp
    simp only [narrowPentagonChart,Set.mem_insert_iff,Set.mem_singleton_iff] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl <;> norm_num
  have hL : ∃ p ∈ narrowPentagonChart, 11*p.1-15*(p.2-(-7)) = -212 :=
    ⟨(-7,2),by simp [narrowPentagonChart],by norm_num⟩
  have hU : ∃ p ∈ narrowPentagonChart, 11*p.1-15*(p.2-(-7)) = -65 :=
    ⟨(5,1),by simp [narrowPentagonChart],by norm_num⟩
  have h' := (strip_optimal_budget narrowPentagonChart (-7) 15 11 (-212) (-65) 150
    (by norm_num) hrows hrange hL hU).mp h
  rw [pentagon_chart_budgets.1] at h'
  norm_num at h'

theorem recovered_pentagon :
    convexHull ℝ (latticePt '' testPentagon) ⊆
        para (latticePt (-9,-7)) (latticePt (5,-5)) (latticePt (14,16)) ∧
      area (para (latticePt (-9,-7)) (latticePt (5,-5)) (latticePt (14,16))) = 150 := by
  constructor
  · apply (lattice_hull_membership_iff _ _ _ _ (by norm_num [idet])).2
    intro p hp
    simp only [testPentagon,Set.mem_insert_iff,Set.mem_singleton_iff] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl <;> norm_num [idet,zsub]
  · rw [exact_para_area,idet_cast]
    norm_num [idet]

def basisHexagon : Set ZPoint := {(-9,-4),(2,-9),(6,-6),(9,4),(8,6),(-7,5)}

theorem recovered_hexagon :
    convexHull ℝ (latticePt '' basisHexagon) ⊆
        para (latticePt (9,-6)) (latticePt (0,19)) (latticePt (-18,-8)) ∧
      area (para (latticePt (9,-6)) (latticePt (0,19)) (latticePt (-18,-8))) = 342 := by
  constructor
  · apply (lattice_hull_membership_iff _ _ _ _ (by norm_num [idet])).2
    intro p hp
    simp only [basisHexagon,Set.mem_insert_iff,Set.mem_singleton_iff] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [idet,zsub]
  · rw [exact_para_area,idet_cast]
    norm_num [idet]

def basisFiveThree : Set ZPoint := {(-9,9),(-4,-8),(3,-4),(4,3),(2,4)}

theorem recovered_five_three :
    convexHull ℝ (latticePt '' basisFiveThree) ⊆
        para (latticePt (4,-12)) (latticePt (0,16)) (latticePt (-13,6)) ∧
      area (para (latticePt (4,-12)) (latticePt (0,16)) (latticePt (-13,6))) = 208 := by
  constructor
  · apply (lattice_hull_membership_iff _ _ _ _ (by norm_num [idet])).2
    intro p hp
    simp only [basisFiveThree,Set.mem_insert_iff,Set.mem_singleton_iff] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl <;> norm_num [idet,zsub]
  · rw [exact_para_area,idet_cast]
    norm_num [idet]

def basisFiveFour : Set ZPoint := {(-7,-9),(6,-9),(3,-2),(-3,8),(-4,4)}

theorem recovered_five_four :
    convexHull ℝ (latticePt '' basisFiveFour) ⊆
        para (latticePt (6,-9)) (latticePt (0,17)) (latticePt (-13,0)) ∧
      area (para (latticePt (6,-9)) (latticePt (0,17)) (latticePt (-13,0))) = 221 := by
  constructor
  · apply (lattice_hull_membership_iff _ _ _ _ (by norm_num [idet])).2
    intro p hp
    simp only [basisFiveFour,Set.mem_insert_iff,Set.mem_singleton_iff] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl <;> norm_num [idet,zsub]
  · rw [exact_para_area,idet_cast]
    norm_num [idet]

def basisFiveFive : Set ZPoint := {(-4,7),(2,-1),(3,-2),(6,1),(9,8)}

theorem recovered_five_five :
    convexHull ℝ (latticePt '' basisFiveFive) ⊆
        para (latticePt (9,-2)) (latticePt (0,10)) (latticePt (-13,-1)) ∧
      area (para (latticePt (9,-2)) (latticePt (0,10)) (latticePt (-13,-1))) = 130 := by
  constructor
  · apply (lattice_hull_membership_iff _ _ _ _ (by norm_num [idet])).2
    intro p hp
    simp only [basisFiveFive,Set.mem_insert_iff,Set.mem_singleton_iff] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl <;> norm_num [idet,zsub]
  · rw [exact_para_area,idet_cast]
    norm_num [idet]

#print axioms basisShift_det
#print axioms basisShift_reading
#print axioms basisShift_parameter
#print axioms basisShift_recover
#print axioms basisShift_iff
#print axioms basisShift_unique
#print axioms directionGate_of_rows
#print axioms basisShift_gate_iff
#print axioms positive_slope_interval
#print axioms negative_slope_interval
#print axioms zero_slope_gate
#print axioms affine_reading_between
#print axioms basisShift_gate_between
#print axioms affine_reading_discrete_convex
#print axioms basisShift_width_discrete_convex
#print axioms pentagon_recovered_basis_direction
#print axioms pentagon_minimum_chart_height
#print axioms pentagon_chart_budgets

#print axioms narrow_pentagon_chart_exact
#print axioms narrow_pentagon_tight_chord_fails
#print axioms recovered_pentagon
#print axioms recovered_hexagon
#print axioms recovered_five_three
#print axioms recovered_five_four
#print axioms recovered_five_five
end SignalY.LatticeParallelogram
