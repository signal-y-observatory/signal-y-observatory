import TriangleReflectedVolume
import PolygonBoundaryRecovery

open Set MeasureTheory
open scoped ENNReal Pointwise BigOperators
noncomputable section

namespace PolygonFanArea
abbrev P := Fin 2 → ℝ

def det (p q : P) : ℝ := p 0*q 1-p 1*q 0

def radial (K : Set P) (x : P) : Set ℝ := {t | 0 ≤ t ∧ t • x ∈ K}

/-- Recover the last point of a ray in the compact hull, without
sampling or replacing the real carrier. -/
theorem ray_endpoint (K : Set P) (hc : IsCompact K) (x : P)
    (hx : x ∈ K) (hn : x ≠ 0) :
    ∃ t : ℝ, 1 ≤ t ∧ t • x ∈ frontier K := by
  have hclosed : IsClosed (radial K x) := by
    unfold radial
    exact isClosed_Ici.inter (hc.isClosed.preimage (by fun_prop))
  have hone : (1:ℝ) ∈ radial K x := ⟨by norm_num,by simpa using hx⟩
  obtain ⟨C,hC⟩ := hc.isBounded.exists_norm_le
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hn
  have hbounded : BddAbove (radial K x) := by
    refine ⟨C/‖x‖,fun t ht => ?_⟩
    apply (le_div_iff₀ hnx).2
    have H := hC (t • x) ht.2
    simpa [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1] using H
  have hgreat := hclosed.isGreatest_csSup ⟨1,hone⟩ hbounded
  let t := sSup (radial K x)
  have ht : t ∈ radial K x := hgreat.1
  have ht1 : 1 ≤ t := hgreat.2 hone
  refine ⟨t,ht1,?_⟩
  rw [frontier,hc.isClosed.closure_eq]
  refine ⟨ht.2,?_⟩
  intro hi
  rw [mem_interior_iff_mem_nhds,Metric.mem_nhds_iff] at hi
  obtain ⟨ε,hε,hball⟩ := hi
  let δ := ε/(2*‖x‖)
  have hd : 0 < δ := div_pos hε (mul_pos (by norm_num) hnx)
  have hdn : δ*‖x‖=ε/2 := by
    dsimp [δ]
    field_simp
  have hmem : (t+δ) • x ∈ K := by
    apply hball
    rw [Metric.mem_ball,dist_eq_norm,add_smul,add_sub_cancel_left,norm_smul,
      Real.norm_eq_abs,abs_of_pos hd,hdn]
    linarith
  have hle := hgreat.2 (show t+δ ∈ radial K x from ⟨by linarith,hmem⟩)
  change t+δ ≤ t at hle
  linarith

theorem open_radial_interior {K : Set P} (hc : Convex ℝ K)
    (h0 : 0 ∈ interior K) (y : P) (hy : y ∈ K)
    (u : ℝ) (hu : 0 < u) (hu1 : u < 1) :
    u • y ∈ interior K := by
  apply hc.openSegment_interior_self_subset_interior h0 hy
  exact ⟨1-u,u,by linarith,hu,by ring,by simp⟩

/-- Two nonzero points on the same ray, both on the actual frontier,
must coincide. -/
theorem ray_unique {K : Set P} (hc : Convex ℝ K) (hk : IsClosed K)
    (h0 : 0 ∈ interior K) (y z : P) (hy : y ∈ frontier K)
    (hz : z ∈ frontier K) (u : ℝ) (hu : 0 < u) (he : y = u • z) : y=z := by
  have hym : y ∈ K := by rw [← hk.closure_eq]; exact hy.1
  have hzm : z ∈ K := by rw [← hk.closure_eq]; exact hz.1
  rcases lt_trichotomy u 1 with h | h | h
  · exfalso
    exact hy.2 (he ▸ open_radial_interior hc h0 z hzm u hu h)
  · simpa [h] using he
  · exfalso
    have hv : 0 < u⁻¹ := inv_pos.mpr hu
    have hv1 : u⁻¹ < 1 := by
      rw [inv_lt_one₀ hu]
      exact h
    have he' : z = u⁻¹ • y := by rw [he,smul_smul,inv_mul_cancel₀ (ne_of_gt hu),one_smul]
    exact hz.2 (he' ▸ open_radial_interior hc h0 y hym u⁻¹ hv hv1)

/-- A triangle with apex zero and its exact two original edge witnesses. -/
def cone (A B : P) : Set P :=
  {x | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a+b ≤ 1 ∧ x = a • A + b • B}

theorem cone_radial (A B x : P) :
    x ∈ cone A B ↔ ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧
      ∃ q ∈ segment ℝ A B, x=r • q := by
  constructor
  · rintro ⟨a,b,ha,hb,hab,rfl⟩
    by_cases h : a+b=0
    · have ha0 : a=0 := by linarith
      have hb0 : b=0 := by linarith
      exact ⟨0,le_rfl,by norm_num,A,left_mem_segment ℝ A B,by simp [ha0,hb0]⟩
    · have hp : 0 < a+b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm h)
      refine ⟨a+b,hp.le,hab, (a/(a+b)) • A + (b/(a+b)) • B,?_,?_⟩
      · exact ⟨_,_,div_nonneg ha hp.le,div_nonneg hb hp.le,by
          rw [← add_div,div_self h],rfl⟩
      · rw [smul_add,smul_smul,smul_smul]
        congr 1 <;> rw [mul_div_cancel₀ _ h]
  · rintro ⟨r,hr,hr1,q,⟨a,b,ha,hb,hab,rfl⟩,rfl⟩
    refine ⟨r*a,r*b,mul_nonneg hr ha,mul_nonneg hr hb,?_,?_⟩
    · rw [← mul_add,hab,mul_one]; exact hr1
    · rw [smul_add,smul_smul,smul_smul]

theorem cone_subset {K : Set P} (hc : Convex ℝ K) (h0 : 0 ∈ K)
    (A B : P) (ha : A ∈ K) (hb : B ∈ K) : cone A B ⊆ K := by
  intro x hx
  obtain ⟨r,hr,hr1,q,hq,rfl⟩ := (cone_radial A B x).mp hx
  have hqK := hc.segment_subset ha hb hq
  simpa using hc h0 hqK (sub_nonneg.mpr hr1) hr (show (1-r)+r=1 by ring)

/-- Given a complete frontier cover, radial recovery supplies all
triangle coverage, not merely vertex coverage. -/
theorem fan_union {ι : Type*} [Nonempty ι] (K : Set P)
    (hc : Convex ℝ K) (hk : IsCompact K) (h0 : 0 ∈ interior K)
    (A B : ι → P)
    (hface : ∀ i, segment ℝ (A i) (B i) ⊆ frontier K)
    (hcover : frontier K ⊆ ⋃ i, segment ℝ (A i) (B i)) :
    K = ⋃ i, cone (A i) (B i) := by
  have h0K := interior_subset h0
  have hmem {i : ι} {p : P} (hp : p ∈ segment ℝ (A i) (B i)) : p ∈ K := by
    rw [← hk.isClosed.closure_eq]
    exact (hface i hp).1
  apply Subset.antisymm
  · intro x hx
    by_cases h : x=0
    · obtain ⟨i⟩ := ‹Nonempty ι›
      exact mem_iUnion.mpr ⟨i,0,0,le_rfl,le_rfl,by norm_num,by simp [h]⟩
    obtain ⟨t,ht,hy⟩ := ray_endpoint K hk x hx h
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hcover hy)
    have ht0 : 0 < t := by linarith
    refine mem_iUnion.mpr ⟨i,(cone_radial _ _ _).2 ⟨t⁻¹,(inv_pos.mpr ht0).le,?_,t • x,hi,?_⟩⟩
    · exact inv_le_one_of_one_le₀ ht
    · rw [smul_smul,inv_mul_cancel₀ (ne_of_gt ht0),one_smul]
  · intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact cone_subset hc h0K _ _ (hmem (left_mem_segment ℝ _ _)) (hmem (right_mem_segment ℝ _ _)) hi

def mat (A B : P) : Matrix (Fin 2) (Fin 2) ℝ := !![A 0,B 0;A 1,B 1]

theorem cone_chart (A B : P) :
    cone A B = Matrix.toLin' (mat A B) '' EllipsoidBoundary.Triangle.T := by
  ext x
  constructor
  · rintro ⟨a,b,ha,hb,hab,rfl⟩
    refine ⟨![a,b],by exact ⟨ha,hb,hab⟩,?_⟩
    ext i; fin_cases i <;> simp [mat,Matrix.toLin'_apply]
  · rintro ⟨p,hp,rfl⟩
    refine ⟨p 0,p 1,hp.1,hp.2.1,hp.2.2,?_⟩
    ext i; fin_cases i <;> simp [mat,Matrix.toLin'_apply,dotProduct,Fin.sum_univ_two] <;> ring

theorem cone_measure (A B : P) : volume (cone A B) = ENNReal.ofReal (|det A B|/2) := by
  rw [cone_chart,Measure.addHaar_image_linearMap,LinearMap.det_toLin',Matrix.det_fin_two,
    EllipsoidBoundary.Triangle.triangle_volume,← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  simp [mat,det]
  ring

theorem cone_compact (A B : P) : IsCompact (cone A B) := by
  rw [cone_chart]
  have hT : IsCompact EllipsoidBoundary.Triangle.T := by
    apply (isCompact_Icc (a := (0:P)) (b := 1)).of_isClosed_subset EllipsoidBoundary.Triangle.triangle_closed
    intro p hp
    refine ⟨fun i => ?_,fun i => ?_⟩
    · fin_cases i
      · exact hp.1
      · exact hp.2.1
    · fin_cases i
      · change p 0 ≤ 1
        linarith [hp.2.1,hp.2.2]
      · change p 1 ≤ 1
        linarith [hp.1,hp.2.2]
  exact hT.image (LinearMap.continuous_of_finiteDimensional _)

theorem radial_segment_null (p : P) : volume (cone p p) = 0 := by
  rw [cone_measure]
  simp [det,mul_comm]

/-- If two distinct frontier faces can meet only at a shared vertex p,
any overlap of their fan triangles stays on that single radial segment.
Empty face intersections satisfy the same hypothesis for any p. -/
theorem overlap_radial {K : Set P} (hc : Convex ℝ K) (hk : IsClosed K)
    (h0 : 0 ∈ interior K) (A B C D p : P)
    (hAB : segment ℝ A B ⊆ frontier K)
    (hCD : segment ℝ C D ⊆ frontier K)
    (hmeet : segment ℝ A B ∩ segment ℝ C D ⊆ {p}) :
    cone A B ∩ cone C D ⊆ cone p p := by
  intro x hx
  obtain ⟨r,hr,hr1,y,hy,he⟩ := (cone_radial _ _ _).mp hx.1
  obtain ⟨s,hs,hs1,z,hz,hf⟩ := (cone_radial _ _ _).mp hx.2
  by_cases h : x=0
  · exact ⟨0,0,le_rfl,le_rfl,by norm_num,by simp [h]⟩
  have hr' : 0 < r := by
    by_contra! hn
    have hrr : r=0 := by linarith
    exact h (by simp [he,hrr])
  have hs' : 0 < s := by
    by_contra! hn
    have hss : s=0 := by linarith
    exact h (by simp [hf,hss])
  have hyz : y = (s/r) • z := by
    calc
      y = r⁻¹ • (r • y) := by rw [smul_smul,inv_mul_cancel₀ (ne_of_gt hr'),one_smul]
      _ = r⁻¹ • (s • z) := by rw [← he,hf]
      _ = (s/r) • z := by rw [smul_smul,div_eq_mul_inv,mul_comm]
  have eq := ray_unique hc hk h0 y z (hAB hy) (hCD hz) (s/r) (div_pos hs' hr') hyz
  have hpoint : y=p := hmeet ⟨hy,eq ▸ hz⟩
  exact ⟨r,0,hr,le_rfl,by simpa using hr1,by simp [he,hpoint]⟩

theorem overlap_null {K : Set P} (hc : Convex ℝ K) (hk : IsClosed K)
    (h0 : 0 ∈ interior K) (A B C D p : P)
    (hAB : segment ℝ A B ⊆ frontier K)
    (hCD : segment ℝ C D ⊆ frontier K)
    (hmeet : segment ℝ A B ∩ segment ℝ C D ⊆ {p}) :
    volume (cone A B ∩ cone C D) = 0 :=
  measure_mono_null (overlap_radial hc hk h0 A B C D p hAB hCD hmeet) (radial_segment_null p)

theorem fan_measure {ι : Type*} [Fintype ι] [Nonempty ι] (K : Set P)
    (hc : Convex ℝ K) (hk : IsCompact K) (h0 : 0 ∈ interior K)
    (A B : ι → P)
    (hface : ∀ i, segment ℝ (A i) (B i) ⊆ frontier K)
    (hcover : frontier K ⊆ ⋃ i, segment ℝ (A i) (B i))
    (hmeet : ∀ i j, i ≠ j → ∃ p,
      segment ℝ (A i) (B i) ∩ segment ℝ (A j) (B j) ⊆ {p}) :
    volume K = ∑ i, ENNReal.ofReal (|det (A i) (B i)|/2) := by
  classical
  rw [fan_union K hc hk h0 A B hface hcover]
  have hd : Pairwise (fun i j => AEDisjoint (volume : Measure P) (cone (A i) (B i)) (cone (A j) (B j))) := by
    intro i j hij
    obtain ⟨p,hp⟩ := hmeet i j hij
    exact overlap_null hc hk.isClosed h0 _ _ _ _ p (hface i) (hface j) hp
  rw [measure_iUnion₀ hd (fun i => (cone_compact (A i) (B i)).isClosed.measurableSet.nullMeasurableSet),
    tsum_fintype]
  exact Finset.sum_congr rfl (fun i _ => cone_measure (A i) (B i))

theorem centered_det (c a b : P) :
    det (a-c) (b-c) = det a b + det c a - det c b := by
  simp [det]
  ring

/-- The two sums involving the common origin cancel through the
cyclic permutation; the total is independent of the center. -/
theorem shoelace_center_independent {ι : Type*} [Fintype ι]
    (v : ι → P) (σ : Equiv.Perm ι) (c : P) :
    (∑ i, det (v i-c) (v (σ i)-c)) = ∑ i, det (v i) (v (σ i)) := by
  simp only [centered_det,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  have h : (∑ i, det c (v (σ i))) = ∑ i, det c (v i) :=
    Equiv.sum_comp σ (fun i => det c (v i))
  rw [h]
  ring

/-- Actual Lebesgue area equals the oriented shoelace reading for a
certified complete face cover with singleton overlaps and nonnegative
orientation. The geometric hypotheses are explicit, not inferred from
an arbitrary list of vertices. -/
theorem fan_shoelace {ι : Type*} [Fintype ι] [Nonempty ι]
    (K : Set P) (hc : Convex ℝ K) (hk : IsCompact K) (h0 : 0 ∈ interior K)
    (v : ι → P) (σ : Equiv.Perm ι) (c : P)
    (hface : ∀ i, segment ℝ (v i-c) (v (σ i)-c) ⊆ frontier K)
    (hcover : frontier K ⊆ ⋃ i, segment ℝ (v i-c) (v (σ i)-c))
    (hmeet : ∀ i j, i ≠ j → ∃ p,
      segment ℝ (v i-c) (v (σ i)-c) ∩ segment ℝ (v j-c) (v (σ j)-c) ⊆ {p})
    (hpos : ∀ i, 0 ≤ det (v i-c) (v (σ i)-c)) :
    volume K = ENNReal.ofReal ((∑ i, det (v i) (v (σ i)))/2) := by
  rw [fan_measure K hc hk h0 (fun i => v i-c) (fun i => v (σ i)-c) hface hcover hmeet]
  simp only [abs_of_nonneg (hpos _)]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => div_nonneg (hpos i) (by norm_num))]
  congr 1
  rw [← Finset.sum_div,shoelace_center_independent v σ c]

#print axioms centered_det
#print axioms shoelace_center_independent
#print axioms fan_shoelace
#print axioms ray_endpoint
#print axioms open_radial_interior
#print axioms ray_unique
#print axioms cone_radial
#print axioms cone_subset
#print axioms fan_union
#print axioms cone_chart
#print axioms cone_measure
#print axioms cone_compact
#print axioms radial_segment_null
#print axioms overlap_radial
#print axioms overlap_null
#print axioms fan_measure
end PolygonFanArea
