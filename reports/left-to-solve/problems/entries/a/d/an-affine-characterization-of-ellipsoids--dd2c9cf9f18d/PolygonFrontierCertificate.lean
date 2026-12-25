import PolygonFanArea

open Set MeasureTheory
open scoped ENNReal BigOperators
namespace PolygonFrontierCertificate
abbrev P := Fin 2 → ℝ
open PolygonFanArea (det)

def side (A B X : P) : ℝ := det (B-A) (X-A)

theorem side_combo (A B X Y : P) (u v : ℝ) (h : u+v=1) :
    side A B (u • X+v • Y) = u*side A B X+v*side A B Y := by
  simp [side,det]
  linear_combination ((B 0-A 0)*A 1-(B 1-A 1)*A 0)*h

theorem side_left (A B : P) : side A B A = 0 := by simp [side,det]
theorem side_right (A B : P) : side A B B = 0 := by simp [side,det]; ring

theorem side_continuous (A B : P) : Continuous (side A B) := by
  unfold side det
  fun_prop

theorem side_center (A B : P) : side A B 0 = det A B := by
  simp [side,det]
  ring

variable {ι : Type*} [Fintype ι]
def halfplanes (A B : ι → P) : Set P := {x | ∀ i, 0 ≤ side (A i) (B i) x}
def strictHalfplanes (A B : ι → P) : Set P := {x | ∀ i, 0 < side (A i) (B i) x}

omit [Fintype ι] in
theorem halfplanes_closed (A B : ι → P) : IsClosed (halfplanes A B) := by
  rw [show halfplanes A B = ⋂ i, {x | 0 ≤ side (A i) (B i) x} by
    ext x; simp [halfplanes]]
  exact isClosed_iInter fun i => isClosed_le continuous_const (side_continuous _ _)

omit [Fintype ι] in
theorem halfplanes_convex (A B : ι → P) : Convex ℝ (halfplanes A B) := by
  intro X hX Y hY u v hu hv huv i
  rw [side_combo _ _ _ _ _ _ huv]
  exact add_nonneg (mul_nonneg hu (hX i)) (mul_nonneg hv (hY i))

theorem strict_open (A B : ι → P) : IsOpen (strictHalfplanes A B) := by
  rw [show strictHalfplanes A B = ⋂ i, {x | 0 < side (A i) (B i) x} by
    ext x; simp [strictHalfplanes]]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (side_continuous _ _)

theorem strict_interior (A B : ι → P) :
    strictHalfplanes A B ⊆ interior (halfplanes A B) :=
  interior_maximal (fun _ h i => (h i).le) (strict_open A B)

/-- A frontier point of the exact halfspace intersection must have an
active side. No sampling of the polygon boundary is used. -/
theorem frontier_active (A B : ι → P) (x : P)
    (hx : x ∈ frontier (halfplanes A B)) :
    x ∈ halfplanes A B ∧ ∃ i, side (A i) (B i) x=0 := by
  rw [frontier,(halfplanes_closed A B).closure_eq] at hx
  refine ⟨hx.1,?_⟩
  by_contra hn
  push Not at hn
  apply hx.2
  exact strict_interior A B (fun i => lt_of_le_of_ne (hx.1 i) (Ne.symm (hn i)))

theorem negative_witness (A B x : P) (hne : A ≠ B) (hz : side A B x=0) :
    x ∉ interior {y | 0 ≤ side A B y} := by
  intro hi
  rw [mem_interior_iff_mem_nhds,Metric.mem_nhds_iff] at hi
  obtain ⟨ε,hε,hball⟩ := hi
  let n : P := ![B 1-A 1, -(B 0-A 0)]
  have hn : n ≠ 0 := by
    intro h
    apply hne
    have h1 := congrFun h 0
    have h0 := congrFun h 1
    simp [n] at h0 h1
    funext i
    fin_cases i
    · change A 0 = B 0; linarith
    · change A 1 = B 1; linarith
  have hnorm : 0 < ‖n‖ := norm_pos_iff.mpr hn
  let δ := ε/(2*‖n‖)
  have hd : 0 < δ := div_pos hε (mul_pos (by norm_num) hnorm)
  have hdn : δ*‖n‖=ε/2 := by
    dsimp [δ]
    field_simp
  have hmem : 0 ≤ side A B (x+δ • n) := by
    apply hball
    rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,
      Real.norm_eq_abs,abs_of_pos hd,hdn]
    linarith
  have hformula : side A B (x+δ • n) =
      side A B x - δ*((B 0-A 0)^2+(B 1-A 1)^2) := by
    simp only [side,det,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    have hn0 : n 0 = B 1-A 1 := rfl
    have hn1 : n 1 = -(B 0-A 0) := rfl
    rw [hn0,hn1]
    ring
  have hsquares : 0 < (B 0-A 0)^2+(B 1-A 1)^2 := by
    by_contra! h
    have h0 : B 0-A 0=0 := by nlinarith [sq_nonneg (B 0-A 0),sq_nonneg (B 1-A 1)]
    have h1 : B 1-A 1=0 := by nlinarith [sq_nonneg (B 0-A 0),sq_nonneg (B 1-A 1)]
    apply hne
    funext i
    fin_cases i
    · change A 0 = B 0; linarith
    · change A 1 = B 1; linarith
  rw [hformula,hz] at hmem
  linarith [mul_pos hd hsquares]

omit [Fintype ι] in
theorem active_frontier (A B : ι → P) (x : P) (i : ι)
    (hne : A i ≠ B i) (hx : x ∈ halfplanes A B)
    (hz : side (A i) (B i) x=0) : x ∈ frontier (halfplanes A B) := by
  rw [frontier,(halfplanes_closed A B).closure_eq]
  refine ⟨hx,?_⟩
  intro hi
  exact negative_witness _ _ _ hne hz (interior_mono (show halfplanes A B ⊆ {y | 0 ≤ side (A i) (B i) y} from fun _ h => h i) hi)

/-- The exact maximal face, including the actual side intersection
and the endpoints, is a certificate, not merely a candidate line. -/
def exactFaces (A B : ι → P) : Prop :=
  ∀ i, A i ≠ B i ∧
    halfplanes A B ∩ {x | side (A i) (B i) x = 0} = segment ℝ (A i) (B i)

omit [Fintype ι] in
theorem faces_subset_frontier (A B : ι → P) (h : exactFaces A B) (i : ι) :
    segment ℝ (A i) (B i) ⊆ frontier (halfplanes A B) := by
  intro x hx
  rw [← (h i).2] at hx
  exact active_frontier A B x i (h i).1 hx.1 hx.2

theorem frontier_eq_faces (A B : ι → P) (h : exactFaces A B) :
    frontier (halfplanes A B) = ⋃ i, segment ℝ (A i) (B i) := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨hm,i,hi⟩ := frontier_active A B x hx
    exact mem_iUnion.mpr ⟨i,by rw [← (h i).2]; exact ⟨hm,hi⟩⟩
  · exact iUnion_subset (faces_subset_frontier A B h)

-- No full-dimensional overlap can remain when a second face has one
-- endpoint strictly inside the first face's halfspace.
omit [Fintype ι] in
theorem singleton_overlap (A B : ι → P) (h : exactFaces A B) (i j : ι)
    (hp : 0 < side (A i) (B i) (A j)) :
    segment ℝ (A i) (B i) ∩ segment ℝ (A j) (B j) ⊆ {B j} := by
  intro x hx
  have hzero := (show x ∈ halfplanes A B ∩ {x | side (A i) (B i) x = 0} from by
    rw [(h i).2]; exact hx.1).2
  have hb : B j ∈ halfplanes A B := by
    have hm := right_mem_segment ℝ (A j) (B j)
    rw [← (h j).2] at hm
    exact hm.1
  obtain ⟨u,v,hu,hv,huv,he⟩ := hx.2
  have hsum : u*side (A i) (B i) (A j)+v*side (A i) (B i) (B j)=0 := by
    rw [← side_combo _ _ _ _ _ _ huv,he]
    exact hzero
  have hu0 : u=0 := by
    by_contra hn
    have hn' := mul_pos (lt_of_le_of_ne hu (Ne.symm hn)) hp
    linarith [mul_nonneg hv (hb i)]
  have hv1 : v=1 := by linarith
  simpa [hu0,hv1] using he.symm

omit [Fintype ι] in
theorem singleton_overlap_right (A B : ι → P) (h : exactFaces A B) (i j : ι)
    (hp : 0 < side (A i) (B i) (B j)) :
    segment ℝ (A i) (B i) ∩ segment ℝ (A j) (B j) ⊆ {A j} := by
  intro x hx
  have hzero := (show x ∈ halfplanes A B ∩ {x | side (A i) (B i) x = 0} from by
    rw [(h i).2]; exact hx.1).2
  have ha : A j ∈ halfplanes A B := by
    have hm := left_mem_segment ℝ (A j) (B j)
    rw [← (h j).2] at hm
    exact hm.1
  obtain ⟨u,v,hu,hv,huv,he⟩ := hx.2
  have hsum : u*side (A i) (B i) (A j)+v*side (A i) (B i) (B j)=0 := by
    rw [← side_combo _ _ _ _ _ _ huv,he]
    exact hzero
  have hv0 : v=0 := by
    by_contra hn
    have hn' := mul_pos (lt_of_le_of_ne hv (Ne.symm hn)) hp
    linarith [mul_nonneg hu (ha i)]
  have hu1 : u=1 := by linarith
  simpa [hu1,hv0] using he.symm

omit [Fintype ι] in
theorem face_overlap (A B : ι → P) (h : exactFaces A B) (i j : ι)
    (hne : segment ℝ (A i) (B i) ≠ segment ℝ (A j) (B j)) :
    ∃ p, segment ℝ (A i) (B i) ∩ segment ℝ (A j) (B j) ⊆ {p} := by
  have htest : ∀ i j : ι, 0 ≤ side (A i) (B i) (A j) ∧ 0 ≤ side (A i) (B i) (B j) := by
    intro i j
    have h1 := left_mem_segment ℝ (A j) (B j)
    have h2 := right_mem_segment ℝ (A j) (B j)
    rw [← (h j).2] at h1 h2
    exact ⟨h1.1 i,h2.1 i⟩
  by_cases h1 : 0 < side (A i) (B i) (A j)
  · exact ⟨B j,singleton_overlap A B h i j h1⟩
  by_cases h2 : 0 < side (A i) (B i) (B j)
  · exact ⟨A j,singleton_overlap_right A B h i j h2⟩
  by_cases h3 : 0 < side (A j) (B j) (A i)
  · exact ⟨B i,by rw [inter_comm]; exact singleton_overlap A B h j i h3⟩
  by_cases h4 : 0 < side (A j) (B j) (B i)
  · exact ⟨A i,by rw [inter_comm]; exact singleton_overlap_right A B h j i h4⟩
  exfalso
  have incl (i j : ι) (h1 : ¬ 0 < side (A i) (B i) (A j))
      (h2 : ¬ 0 < side (A i) (B i) (B j)) :
      segment ℝ (A j) (B j) ⊆ segment ℝ (A i) (B i) := by
    rw [← (h i).2]
    rintro x ⟨u,v,hu,hv,huv,rfl⟩
    have ha := left_mem_segment ℝ (A j) (B j)
    have hb := right_mem_segment ℝ (A j) (B j)
    rw [← (h j).2] at ha hb
    refine ⟨halfplanes_convex A B ha.1 hb.1 hu hv huv,?_⟩
    change side (A i) (B i) (u • A j+v • B j)=0
    rw [side_combo _ _ _ _ _ _ huv]
    have hz1 : side (A i) (B i) (A j)=0 := le_antisymm (le_of_not_gt h1) (htest i j).1
    have hz2 : side (A i) (B i) (B j)=0 := le_antisymm (le_of_not_gt h2) (htest i j).2
    simp [hz1,hz2]
  exact hne (Subset.antisymm (incl j i h3 h4) (incl i j h1 h2))

/-- All fan hypotheses now follow from exact finite halfplane and face
certificates plus distinct maximal segments and a strict center. -/
theorem certified_fan_area [Nonempty ι] (A B : ι → P)
    (hk : IsCompact (halfplanes A B)) (h : exactFaces A B)
    (hcenter : ∀ i, 0 < side (A i) (B i) 0)
    (hdistinct : ∀ i j, i ≠ j → segment ℝ (A i) (B i) ≠ segment ℝ (A j) (B j)) :
    volume (halfplanes A B) = ENNReal.ofReal ((∑ i, det (A i) (B i))/2) := by
  have h0 := strict_interior A B hcenter
  have hp : ∀ i, 0 ≤ det (A i) (B i) := by
    intro i
    rw [← side_center]
    exact (hcenter i).le
  rw [PolygonFanArea.fan_measure (halfplanes A B) (halfplanes_convex A B)
      hk h0 A B (faces_subset_frontier A B h) (le_of_eq (frontier_eq_faces A B h))
      (fun i j hij => face_overlap A B h i j (hdistinct i j hij))]
  simp only [abs_of_nonneg (hp _)]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => div_nonneg (hp i) (by norm_num))]
  congr 1
  rw [Finset.sum_div]

theorem interior_iff_strict (A B : ι → P) (hne : ∀ i, A i ≠ B i) (x : P) :
    x ∈ interior (halfplanes A B) ↔ x ∈ strictHalfplanes A B := by
  refine ⟨?_,fun h => strict_interior A B h⟩
  intro hx i
  have hpos : 0 ≤ side (A i) (B i) x := interior_subset hx i
  by_contra! hn
  have hzero : side (A i) (B i) x = 0 := le_antisymm hn hpos
  exact negative_witness _ _ _ (hne i) hzero
    (interior_mono (show halfplanes A B ⊆ {y | 0 ≤ side (A i) (B i) y} from fun _ h => h i) hx)

omit [Fintype ι] in
theorem original_hull_subset {κ : Type*} (p : κ → P) (A B : ι → P)
    (hside : ∀ i j, 0 ≤ side (A i) (B i) (p j)) :
    convexHull ℝ (range p) ⊆ halfplanes A B :=
  convexHull_min (by rintro _ ⟨j,rfl⟩ i; exact hside i j) (halfplanes_convex A B)

/-- The original hull, not a replacement polygon, gets the area reading.
The reverse membership inclusion remains an explicit certificate. -/
theorem original_hull_area {κ : Type*} [Fintype κ] [Nonempty ι]
    (p : κ → P) (A B : ι → P)
    (hside : ∀ i j, 0 ≤ side (A i) (B i) (p j))
    (hreverse : halfplanes A B ⊆ convexHull ℝ (range p))
    (hface : ∀ i, A i ≠ B i ∧
      convexHull ℝ (range p) ∩ {x | side (A i) (B i) x = 0} = segment ℝ (A i) (B i))
    (h0 : 0 ∈ interior (convexHull ℝ (range p)))
    (hdistinct : ∀ i j, i ≠ j → segment ℝ (A i) (B i) ≠ segment ℝ (A j) (B j)) :
    volume (convexHull ℝ (range p)) = ENNReal.ofReal ((∑ i, det (A i) (B i))/2) := by
  have he := Subset.antisymm (original_hull_subset p A B hside) hreverse
  have hk : IsCompact (convexHull ℝ (range p)) := (finite_range p).isCompact_convexHull ℝ
  rw [he] at hface h0 hk ⊢
  exact certified_fan_area A B hk hface
    ((interior_iff_strict A B (fun i => (hface i).1) 0).mp h0)
    hdistinct

#print axioms interior_iff_strict
#print axioms original_hull_subset
#print axioms original_hull_area
#print axioms side_combo
#print axioms side_left
#print axioms side_right
#print axioms side_continuous
#print axioms side_center
#print axioms halfplanes_closed
#print axioms halfplanes_convex
#print axioms strict_open
#print axioms strict_interior
#print axioms frontier_active
#print axioms negative_witness
#print axioms active_frontier
#print axioms faces_subset_frontier
#print axioms frontier_eq_faces
#print axioms singleton_overlap
#print axioms singleton_overlap_right
#print axioms face_overlap
#print axioms certified_fan_area
end PolygonFrontierCertificate
