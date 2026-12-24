import LatticeParallelogramSearch

/-! Primitive-direction charts retain the original lattice. The support-only
restriction is tested against an explicit integer budget, not substituted for
the general enclosure problem. -/
namespace SignalY.LatticeParallelogram
open MeasureTheory Set

def latticeChart (d w p : ZPoint) : ZPoint := (idet p w, idet d p)
def recoverChart (d w q : ZPoint) : ZPoint :=
  (q.1*d.1+q.2*w.1,q.1*d.2+q.2*w.2)

theorem latticeChart_recover (d w p : ZPoint) (h : idet d w = 1) :
    recoverChart d w (latticeChart d w p) = p := by
  have hx := (integer_origin_numerators p d w).1
  have hy := (integer_origin_numerators p d w).2
  rw [h,one_mul] at hx hy
  exact Prod.ext hx.symm hy.symm

theorem recover_latticeChart (d w q : ZPoint) (h : idet d w = 1) :
    latticeChart d w (recoverChart d w q) = q := by
  apply Prod.ext
  · change idet (recoverChart d w q) w = q.1
    calc
      _ = q.1*idet d w := by simp [recoverChart,idet]; ring
      _ = _ := by rw [h,mul_one]
  · change idet d (recoverChart d w q) = q.2
    calc
      _ = q.2*idet d w := by simp [recoverChart,idet]; ring
      _ = _ := by rw [h,mul_one]

theorem latticeChart_det (d w p q : ZPoint) (h : idet d w = 1) :
    idet (latticeChart d w p) (latticeChart d w q) = idet p q := by
  calc
    _ = idet d w * idet p q := by simp [latticeChart,idet]; ring
    _ = _ := by rw [h,one_mul]

theorem strip_membership (a b m k H : ℤ) (p : ZPoint)
    (hm : 0 < m) (hH : 0 < H) :
    latticePt p ∈ para (latticePt (a,b)) (latticePt (m,0)) (latticePt (k,H)) ↔
    b ≤ p.2 ∧ p.2 ≤ b+H ∧
    H*a ≤ H*p.1-k*(p.2-b) ∧ H*p.1-k*(p.2-b) ≤ H*(a+m) := by
  rw [integer_membership_iff _ _ _ _ (by simpa [idet] using mul_pos hm hH)]
  simp only [idet,zsub,sub_zero,zero_mul]
  constructor
  · rintro ⟨h1,h2,h3,h4⟩
    have hy : 0 ≤ p.2-b := nonneg_of_mul_nonneg_right h3 hm
    have hy' : p.2-b ≤ H := le_of_not_gt (fun h => (not_lt_of_ge h4) (mul_lt_mul_of_pos_left h hm))
    exact ⟨by linarith,by linarith,by nlinarith,by nlinarith⟩
  · rintro ⟨h1,h2,h3,h4⟩
    exact ⟨by nlinarith,by nlinarith,
      mul_nonneg hm.le (by linarith),
      mul_le_mul_of_nonneg_left (by linarith) hm.le⟩

/-- For a fixed lower row b, height H and horizontal shear k, the integer
corner a is the only remaining offset. This is exact, not rounded
real-parallelogram membership. -/
theorem strip_hull_iff (S : Set ZPoint) (a b m k H : ℤ)
    (hm : 0 < m) (hH : 0 < H) :
    convexHull ℝ (latticePt '' S) ⊆
      para (latticePt (a,b)) (latticePt (m,0)) (latticePt (k,H)) ↔
    ∀ p ∈ S, b ≤ p.2 ∧ p.2 ≤ b+H ∧
      H*a ≤ H*p.1-k*(p.2-b) ∧ H*p.1-k*(p.2-b) ≤ H*(a+m) := by
  constructor
  · intro hs p hp
    exact (strip_membership a b m k H p hm hH).mp
      (hs (subset_convexHull ℝ _ ⟨p,hp,rfl⟩))
  · intro hs
    apply (lattice_hull_membership_iff _ _ _ _ (by simpa [idet] using mul_pos hm hH)).2
    intro p hp
    exact (integer_membership_iff _ _ _ _ (by simpa [idet] using mul_pos hm hH)).mp
      ((strip_membership a b m k H p hm hH).mpr (hs p hp))

theorem strip_area (a b m k H : ℤ) (hm : 0 < m) (hH : 0 < H) :
    area (para (latticePt (a,b)) (latticePt (m,0)) (latticePt (k,H))) =
      (m*H : ℤ) := by
  rw [exact_para_area,idet_cast]
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hH' : 0 < (H:ℝ) := by exact_mod_cast hH
  simp [idet,abs_of_pos hm',abs_of_pos hH']

def sixPoints : Finset ZPoint :=
  {(-5,5),(-2,-3),(-1,-4),(1,-3),(5,2),(2,3)}
def edgeDirections : Finset ZPoint :=
  {(3,-8),(1,-1),(2,1),(4,5),(-3,1),(-7,2)}
theorem integer_pair_bounds (o u v p q : ZPoint) (hD : 0 < idet u v)
    (hp : latticePt p ∈ para (latticePt o) (latticePt u) (latticePt v))
    (hq : latticePt q ∈ para (latticePt o) (latticePt u) (latticePt v)) :
    |idet (zsub p q) v| ≤ idet u v ∧ |idet u (zsub p q)| ≤ idet u v := by
  have hs := membership_displacement_bounds (latticePt q) (latticePt p)
    (latticePt o) (latticePt u) (latticePt v) hq hp
  simp only [lattice_sub,idet_cast] at hs
  have hd : 0 < (idet u v:ℝ) := by exact_mod_cast hD
  rw [abs_of_pos hd] at hs
  exact_mod_cast hs

theorem hexagon_candidate_origins_fail (o u v : ZPoint)
    (h : ∀ p ∈ sixPoints, latticePt p ∈ para (latticePt o) (latticePt u) (latticePt v))
    (hD : 0 < idet u v)
    (hp : (u,v) ∈ ({((7,-7),(6,6)),((-7,7),(-6,-6)),((8,4),(-6,8)),((-8,-4),(6,-8)),
      ((8,4),(-4,9)),((-8,-4),(4,-9))} : Finset (ZPoint × ZPoint))) : False := by
  simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at hp
  rcases hp with hu|hu|hu|hu|hu|hu <;>
    rcases hu with ⟨rfl,rfl⟩ <;>
    have ha := (integer_membership_iff _ _ _ (-5,5) hD).mp (h _ (by simp [sixPoints])) <;>
    have hb := (integer_membership_iff _ _ _ (-2,-3) hD).mp (h _ (by simp [sixPoints])) <;>
    have hc := (integer_membership_iff _ _ _ (-1,-4) hD).mp (h _ (by simp [sixPoints])) <;>
    have hd := (integer_membership_iff _ _ _ (1,-3) hD).mp (h _ (by simp [sixPoints])) <;>
    have he' := (integer_membership_iff _ _ _ (5,2) hD).mp (h _ (by simp [sixPoints])) <;>
    have hf := (integer_membership_iff _ _ _ (2,3) hD).mp (h _ (by simp [sixPoints])) <;>
    norm_num [idet,zsub] at ha hb hc hd he' hf <;> omega

theorem hexagon_budget_witness :
    convexHull ℝ (latticePt '' (↑sixPoints : Set ZPoint)) ⊆
      para (latticePt (6,-6)) (latticePt (0,8)) (latticePt (-11,3)) := by
  apply (lattice_hull_membership_iff _ _ _ _ (by norm_num [idet])).2
  intro p hp
  change p ∈ sixPoints at hp
  simp only [sixPoints,Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [idet,zsub]

theorem hexagon_budget_area :
    area (para (latticePt (6,-6)) (latticePt (0,8)) (latticePt (-11,3))) = 88 := by
  rw [exact_para_area,idet_cast]
  norm_num [idet]

#print axioms latticeChart_recover
#print axioms recover_latticeChart
#print axioms latticeChart_det
#print axioms strip_membership
#print axioms strip_hull_iff
#print axioms strip_area
#print axioms integer_pair_bounds
#print axioms hexagon_candidate_origins_fail
#print axioms hexagon_budget_witness
#print axioms hexagon_budget_area
end SignalY.LatticeParallelogram
