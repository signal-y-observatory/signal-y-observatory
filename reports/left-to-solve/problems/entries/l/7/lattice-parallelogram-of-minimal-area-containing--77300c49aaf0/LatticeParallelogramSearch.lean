import LatticeParallelogramSmall

/-! A complete finite candidate bound for any full-dimensional polygon
with a fixed independent triangle. Exact integral determinant intervals
provide the enclosure test; no metric rounding is involved. -/
namespace SignalY.LatticeParallelogram
open MeasureTheory Set
noncomputable section

theorem det_swap_neg (u v : Point) : det2 u v = -det2 v u := by
  simp [det2]; ring

theorem abs_det_swap (u v : Point) : |det2 u v| = |det2 v u| := by
  rw [det_swap_neg u v,abs_neg]

theorem membership_displacement_bounds (a b o u v : Point)
    (ha : a ∈ para o u v) (hb : b ∈ para o u v) :
    |det2 (b-a) v| ≤ |det2 u v| ∧ |det2 u (b-a)| ≤ |det2 u v| := by
  obtain ⟨sa,hsa,ta,hta,ha'⟩ := ha
  obtain ⟨sb,hsb,tb,htb,hb'⟩ := hb
  have hs : |sb-sa| ≤ 1 := abs_le.mpr ⟨by linarith [hsa.2,hsb.1],by linarith [hsa.1,hsb.2]⟩
  have ht : |tb-ta| ≤ 1 := abs_le.mpr ⟨by linarith [hta.2,htb.1],by linarith [hta.1,htb.2]⟩
  have h1 : det2 (b-a) v = (sb-sa)*det2 u v := by
    rw [ha',hb']; simp [det2,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]; ring
  have h2 : det2 u (b-a) = (tb-ta)*det2 u v := by
    rw [ha',hb']; simp [det2,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]; ring
  rw [h1,h2,abs_mul,abs_mul]
  exact ⟨mul_le_of_le_one_left (abs_nonneg _) hs,mul_le_of_le_one_left (abs_nonneg _) ht⟩

def searchBound (e f : Point) (K : ℝ) (i : Fin 2) : ℝ :=
  K*(|e i|+|f i|)/|det2 e f|

theorem bounded_vector (e f w : Point) (K : ℝ) (i : Fin 2)
    (hD : det2 e f ≠ 0)
    (he : |det2 e w| ≤ K) (hf : |det2 w f| ≤ K) :
    |w i| ≤ searchBound e f K i := by
  have hid : w i*det2 e f = det2 w f*e i+det2 e w*f i := by
    fin_cases i <;> simp [det2] <;> ring
  unfold searchBound
  apply (le_div_iff₀ (abs_pos.mpr hD)).2
  rw [← abs_mul,hid]
  calc
    _ ≤ |det2 w f*e i|+|det2 e w*f i| := abs_add_le _ _
    _ = |det2 w f| * |e i|+|det2 e w| * |f i| := by rw [abs_mul,abs_mul]
    _ ≤ K * |e i|+K * |f i| := add_le_add
      (mul_le_mul_of_nonneg_right hf (abs_nonneg _)) (mul_le_mul_of_nonneg_right he (abs_nonneg _))
    _ = _ := by ring

theorem enclosure_side_bounds (a b c o u v : Point) (K : ℝ)
    (hD : det2 (b-a) (c-a) ≠ 0)
    (ha : a ∈ para o u v) (hb : b ∈ para o u v) (hc : c ∈ para o u v)
    (hK : |det2 u v| ≤ K) (i : Fin 2) :
    |u i| ≤ searchBound (b-a) (c-a) K i ∧
    |v i| ≤ searchBound (b-a) (c-a) K i := by
  have h1 := membership_displacement_bounds a b o u v ha hb
  have h2 := membership_displacement_bounds a c o u v ha hc
  exact ⟨bounded_vector _ _ u K i hD (by rw [abs_det_swap]; exact h1.2.trans hK) (h2.2.trans hK),
    bounded_vector _ _ v K i hD (h1.1.trans hK) (by rw [abs_det_swap]; exact h2.1.trans hK)⟩

theorem enclosure_origin_bound (a o u v : Point) (M : ℝ) (i : Fin 2)
    (ha : a ∈ para o u v) (hu : |u i| ≤ M) (hv : |v i| ≤ M) :
    |o i| ≤ |a i|+2*M := by
  obtain ⟨s,hs,t,ht,he⟩ := ha
  have hie := congrFun he i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hie
  have ho : o i = a i - (s*u i+t*v i) := by linarith
  rw [ho]
  calc
    _ ≤ |a i|+|s*u i+t*v i| := by
      simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (a i) (-(s*u i+t*v i))
    _ ≤ |a i|+(|s*u i|+|t*v i|) := add_le_add (le_refl _) (abs_add_le _ _)
    _ = |a i|+(s*|u i|+t*|v i|) := by rw [abs_mul,abs_mul,abs_of_nonneg hs.1,abs_of_nonneg ht.1]
    _ ≤ |a i|+(|u i|+|v i|) := add_le_add (le_refl _)
      (add_le_add (mul_le_of_le_one_left (abs_nonneg _) hs.2) (mul_le_of_le_one_left (abs_nonneg _) ht.2))
    _ ≤ |a i|+2*M := by linarith

theorem enclosure_complete_bounds (a b c o u v : Point) (K : ℝ)
    (hD : det2 (b-a) (c-a) ≠ 0)
    (ha : a ∈ para o u v) (hb : b ∈ para o u v) (hc : c ∈ para o u v)
    (hK : area (para o u v) ≤ K) (i : Fin 2) :
    |u i| ≤ searchBound (b-a) (c-a) K i ∧
    |v i| ≤ searchBound (b-a) (c-a) K i ∧
    |o i| ≤ |a i|+2*searchBound (b-a) (c-a) K i := by
  rw [exact_para_area] at hK
  have h := enclosure_side_bounds a b c o u v K hD ha hb hc hK i
  exact ⟨h.1,h.2,enclosure_origin_bound a o u v _ i ha h.1 h.2⟩

abbrev ZPoint := ℤ × ℤ
def idet (u v : ZPoint) : ℤ := u.1*v.2-u.2*v.1
def zsub (a b : ZPoint) : ZPoint := (a.1-b.1,a.2-b.2)

theorem idet_cast (u v : ZPoint) :
    det2 (latticePt u) (latticePt v) = (idet u v : ℝ) := int_det u v

theorem integer_membership_iff (o u v x : ZPoint) (hD : 0 < idet u v) :
    latticePt x ∈ para (latticePt o) (latticePt u) (latticePt v) ↔
    0 ≤ idet (zsub x o) v ∧ idet (zsub x o) v ≤ idet u v ∧
    0 ≤ idet u (zsub x o) ∧ idet u (zsub x o) ≤ idet u v := by
  have hDr : 0 < (idet u v:ℝ) := by exact_mod_cast hD
  have hDn : det2 (latticePt u) (latticePt v) ≠ 0 := by rw [idet_cast]; exact hDr.ne'
  rw [exact_membership _ _ _ _ hDn]
  unfold firstCoord secondCoord
  simp only [lattice_sub,idet_cast]
  change ((idet (zsub x o) v:ℝ)/(idet u v:ℝ) ∈ Icc (0:ℝ) 1 ∧
    (idet u (zsub x o):ℝ)/(idet u v:ℝ) ∈ Icc (0:ℝ) 1) ↔ _
  simp only [Set.mem_Icc,le_div_iff₀ hDr,div_le_iff₀ hDr,zero_mul,one_mul]
  norm_cast; tauto

theorem integer_origin_numerators (o u v : ZPoint) :
    idet u v*o.1 = idet o v*u.1+idet u o*v.1 ∧
    idet u v*o.2 = idet o v*u.2+idet u o*v.2 := by
  constructor <;> simp [idet] <;> ring

theorem integer_origin_recover (u v : ZPoint) (q r : ℤ)
    (hD : idet u v ≠ 0)
    (hx : idet u v ∣ q*u.1+r*v.1)
    (hy : idet u v ∣ q*u.2+r*v.2) :
    ∃ o : ZPoint, idet o v = q ∧ idet u o = r := by
  obtain ⟨x,hx⟩ := hx
  obtain ⟨y,hy⟩ := hy
  refine ⟨(x,y),?_,?_⟩
  · apply mul_left_cancel₀ hD
    change idet u v * (x*v.2-y*v.1) = idet u v*q
    calc
      _ = (idet u v*x)*v.2-(idet u v*y)*v.1 := by ring
      _ = _ := by rw [← hx,← hy]; simp [idet]; ring
  · apply mul_left_cancel₀ hD
    change idet u v*(u.1*y-u.2*x) = idet u v*r
    calc
      _ = u.1*(idet u v*y)-u.2*(idet u v*x) := by ring
      _ = _ := by rw [← hx,← hy]; simp [idet]; ring

theorem idet_sub_left (x o v : ZPoint) : idet (zsub x o) v = idet x v-idet o v := by
  simp [idet,zsub]; ring

theorem idet_sub_right (u x o : ZPoint) : idet u (zsub x o) = idet u x-idet u o := by
  simp [idet,zsub]; ring

theorem origin_interval_iff (S : Set ZPoint) (u v : ZPoint) (hD : 0 < idet u v) :
    (∃ o : ZPoint, ∀ x ∈ S, latticePt x ∈ para (latticePt o) (latticePt u) (latticePt v)) ↔
    (∃ q r : ℤ,
      (idet u v ∣ q*u.1+r*v.1) ∧ (idet u v ∣ q*u.2+r*v.2) ∧
      ∀ x ∈ S, idet x v-idet u v ≤ q ∧ q ≤ idet x v ∧
        idet u x-idet u v ≤ r ∧ r ≤ idet u x) := by
  constructor
  · rintro ⟨o,ho⟩
    have hn := integer_origin_numerators o u v
    refine ⟨idet o v,idet u o,⟨o.1,hn.1.symm⟩,⟨o.2,hn.2.symm⟩,?_⟩
    intro x hx
    have h := (integer_membership_iff o u v x hD).1 (ho x hx)
    rw [idet_sub_left,idet_sub_right] at h
    omega
  · rintro ⟨q,r,hx,hy,hbounds⟩
    obtain ⟨o,hq,hr⟩ := integer_origin_recover u v q r hD.ne' hx hy
    refine ⟨o,?_⟩
    intro x hx'
    apply (integer_membership_iff o u v x hD).2
    rw [idet_sub_left,idet_sub_right,hq,hr]
    have hb := hbounds x hx'
    omega

theorem lattice_hull_membership_iff (S : Set ZPoint) (o u v : ZPoint) (hD : 0 < idet u v) :
    convexHull ℝ (latticePt '' S) ⊆ para (latticePt o) (latticePt u) (latticePt v) ↔
    ∀ x ∈ S, 0 ≤ idet (zsub x o) v ∧ idet (zsub x o) v ≤ idet u v ∧
      0 ≤ idet u (zsub x o) ∧ idet u (zsub x o) ≤ idet u v := by
  constructor
  · intro h x hx
    exact (integer_membership_iff _ _ _ _ hD).1 (h (subset_convexHull ℝ _ ⟨x,hx,rfl⟩))
  · intro h
    apply convexHull_min _ (para_convex _ _ _)
    rintro _ ⟨x,hx,rfl⟩
    exact (integer_membership_iff _ _ _ _ hD).2 (h x hx)

theorem para_swap_sides (o u v : Point) : para o u v = para o v u := by
  ext x
  constructor
  · rintro ⟨s,hs,t,ht,rfl⟩
    exact ⟨t,ht,s,hs,by abel⟩
  · rintro ⟨s,hs,t,ht,rfl⟩
    exact ⟨t,ht,s,hs,by abel⟩

theorem para_reverse_first (o u v : Point) : para o u v = para (o+u) (-u) v := by
  ext x
  constructor
  · rintro ⟨s,hs,t,ht,rfl⟩
    refine ⟨1-s,⟨by linarith [hs.2],by linarith [hs.1]⟩,t,ht,?_⟩
    funext i
    simp [Pi.add_apply,Pi.smul_apply,Pi.neg_apply,smul_eq_mul]
    ring
  · rintro ⟨s,hs,t,ht,rfl⟩
    refine ⟨1-s,⟨by linarith [hs.2],by linarith [hs.1]⟩,t,ht,?_⟩
    funext i
    simp [Pi.add_apply,Pi.smul_apply,Pi.neg_apply,smul_eq_mul]
    ring

theorem para_reverse_second (o u v : Point) : para o u v = para (o+v) u (-v) := by
  calc
    _ = para o v u := para_swap_sides _ _ _
    _ = para (o+v) (-v) u := para_reverse_first _ _ _
    _ = _ := para_swap_sides _ _ _

def latticeBox (N : ℕ) : Set ZPoint :=
    Icc (- (N:ℤ)) (N:ℤ) ×ˢ Icc (- (N:ℤ)) (N:ℤ)

theorem latticeBox_finite (N : ℕ) : (latticeBox N).Finite :=
  (Set.finite_Icc _ _).prod (Set.finite_Icc _ _)

theorem latticeBox_of_coordinate_bound (z : ZPoint) (N : ℕ)
    (h : ∀ i : Fin 2, |latticePt z i| ≤ (N:ℝ)) : z ∈ latticeBox N := by
  have h0 := abs_le.mp (h 0)
  have h1 := abs_le.mp (h 1)
  change -(N:ℝ) ≤ (z.1:ℝ) ∧ (z.1:ℝ) ≤ N at h0
  change -(N:ℝ) ≤ (z.2:ℝ) ∧ (z.2:ℝ) ≤ N at h1
  exact ⟨⟨by exact_mod_cast h0.1,by exact_mod_cast h0.2⟩,
    ⟨by exact_mod_cast h1.1,by exact_mod_cast h1.2⟩⟩

theorem finite_lattice_candidate_space (a b c : Point) (K : ℝ)
    (hD : det2 (b-a) (c-a) ≠ 0) :
    {p : ZPoint × ZPoint × ZPoint |
      a ∈ para (latticePt p.1) (latticePt p.2.1) (latticePt p.2.2) ∧
      b ∈ para (latticePt p.1) (latticePt p.2.1) (latticePt p.2.2) ∧
      c ∈ para (latticePt p.1) (latticePt p.2.1) (latticePt p.2.2) ∧
      area (para (latticePt p.1) (latticePt p.2.1) (latticePt p.2.2)) ≤ K}.Finite := by
  let M := searchBound (b-a) (c-a) K
  obtain ⟨N,hN⟩ := exists_nat_gt (|a 0|+|a 1|+2*|M 0|+2*|M 1|+1)
  have hM : ∀ i : Fin 2, M i ≤ (N:ℝ) := by
    intro i
    fin_cases i
    · change M 0 ≤ (N:ℝ)
      linarith [le_abs_self (M 0),le_abs_self (M 1),abs_nonneg (M 0),abs_nonneg (M 1),abs_nonneg (a 0),abs_nonneg (a 1)]
    · change M 1 ≤ (N:ℝ)
      linarith [le_abs_self (M 0),le_abs_self (M 1),abs_nonneg (M 0),abs_nonneg (M 1),abs_nonneg (a 0),abs_nonneg (a 1)]
  have hO : ∀ i : Fin 2, |a i|+2*M i ≤ (N:ℝ) := by
    intro i
    fin_cases i
    · change |a 0|+2*M 0 ≤ (N:ℝ)
      linarith [le_abs_self (M 0),le_abs_self (M 1),abs_nonneg (M 0),abs_nonneg (M 1),abs_nonneg (a 0),abs_nonneg (a 1)]
    · change |a 1|+2*M 1 ≤ (N:ℝ)
      linarith [le_abs_self (M 0),le_abs_self (M 1),abs_nonneg (M 0),abs_nonneg (M 1),abs_nonneg (a 0),abs_nonneg (a 1)]
  apply ((latticeBox_finite N).prod ((latticeBox_finite N).prod (latticeBox_finite N))).subset
  intro p hp
  have h i := enclosure_complete_bounds a b c (latticePt p.1) (latticePt p.2.1)
    (latticePt p.2.2) K hD hp.1 hp.2.1 hp.2.2.1 hp.2.2.2 i
  exact ⟨latticeBox_of_coordinate_bound _ _ (fun i => (h i).2.2.trans (hO i)),
    latticeBox_of_coordinate_bound _ _ (fun i => (h i).1.trans (hM i)),
    latticeBox_of_coordinate_bound _ _ (fun i => (h i).2.1.trans (hM i))⟩

def testPentagon : Set ZPoint := {(-9,-7),(-6,-7),(1,-6),(4,5),(5,9)}

theorem test_pentagon_enclosure :
    convexHull ℝ (latticePt '' testPentagon) ⊆
      para (latticePt (-9,-7)) (latticePt (3,-7)) (latticePt (14,16)) := by
  apply (lattice_hull_membership_iff _ _ _ _ (by norm_num [idet])).2
  intro x hx
  simp only [testPentagon,Set.mem_insert_iff,Set.mem_singleton_iff] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl <;> norm_num [idet,zsub]

theorem test_pentagon_ratio_two :
    area (para (latticePt (-9,-7)) (latticePt (3,-7)) (latticePt (14,16))) ≤
      2*area (convexHull ℝ (latticePt '' testPentagon)) := by
  let F := convexHull ℝ (latticePt '' testPentagon)
  have hF : (latticePt '' testPentagon).Finite := by unfold testPentagon; exact
    (by simp : ({(-9,-7),(-6,-7),(1,-6),(4,5),(5,9)}:Set ZPoint).Finite).image latticePt
  have hsubset := triangle_in_convex F (latticePt (-9,-7)) (latticePt (1,-6)) (latticePt (5,9))
    (convex_convexHull ℝ _)
    (subset_convexHull ℝ _ ⟨(-9,-7),by simp [testPentagon],rfl⟩)
    (subset_convexHull ℝ _ ⟨(1,-6),by simp [testPentagon],rfl⟩)
    (subset_convexHull ℝ _ ⟨(5,9),by simp [testPentagon],rfl⟩)
  have hle : area (triangle (latticePt (-9,-7)) (latticePt (1,-6)) (latticePt (5,9))) ≤ area F :=
    ENNReal.toReal_mono (hF.isCompact_convexHull ℝ).measure_ne_top (measure_mono hsubset)
  rw [triangle_area,lattice_sub,lattice_sub,idet_cast] at hle
  rw [exact_para_area,idet_cast]
  norm_num [idet] at hle ⊢
  change (146:ℝ) ≤ 2*area F
  linarith

#print axioms det_swap_neg
#print axioms abs_det_swap
#print axioms membership_displacement_bounds
#print axioms bounded_vector
#print axioms enclosure_side_bounds
#print axioms enclosure_origin_bound
#print axioms enclosure_complete_bounds
#print axioms idet_cast
#print axioms integer_membership_iff
#print axioms integer_origin_numerators
#print axioms integer_origin_recover
#print axioms idet_sub_left
#print axioms idet_sub_right
#print axioms origin_interval_iff
#print axioms lattice_hull_membership_iff
#print axioms para_swap_sides
#print axioms para_reverse_first
#print axioms para_reverse_second
#print axioms latticeBox_finite
#print axioms latticeBox_of_coordinate_bound
#print axioms finite_lattice_candidate_space
#print axioms test_pentagon_enclosure
#print axioms test_pentagon_ratio_two

end
end SignalY.LatticeParallelogram
