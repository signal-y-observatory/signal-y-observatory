import TriangleReflectedHull

open Set MeasureTheory
open scoped ENNReal Pointwise
noncomputable section
namespace EllipsoidBoundary.Triangle

open OMA.S_mo_286244 (f)

theorem triangle_closed : IsClosed T := by
  unfold T
  apply IsClosed.inter (isClosed_le continuous_const (continuous_apply 0))
  exact (isClosed_le continuous_const (continuous_apply 1)).inter
    (isClosed_le ((continuous_apply 0).add (continuous_apply 1)) continuous_const)

theorem reflection_involution (t : ℝ) (p : P) :
    reflected t (reflected t p) = p := by unfold reflected; abel

theorem reflected_eq_preimage (t : ℝ) :
    reflected t '' T = reflected t ⁻¹' T := by
  ext p; constructor
  · rintro ⟨q,hq,rfl⟩
    change reflected t (reflected t q) ∈ T
    rwa [reflection_involution]
  · intro hp
    exact ⟨reflected t p,hp,reflection_involution t p⟩

theorem reflected_closed (t : ℝ) : IsClosed (reflected t '' T) := by
  rw [reflected_eq_preimage]
  exact triangle_closed.preimage (by unfold reflected; fun_prop)

theorem reflected_volume (t : ℝ) : volume (reflected t '' T) = volume T := by
  have he : (reflected t) = fun p : P => -p + (2 : ℝ) • anchor t := by
    funext p; unfold reflected; abel
  rw [he, ← Set.image_image (f := fun p : P => -p) (g := fun p => p + (2 : ℝ) • anchor t),
    image_add_right, measure_preimage_add_right]
  have him : (fun p : P => -p) '' T = (fun p : P => -p) ⁻¹' T := by
    ext x; constructor
    · rintro ⟨y,hy,rfl⟩; simpa using hy
    · intro hx; exact ⟨-x,hx,neg_neg x⟩
  rw [him]
  exact (Measure.measurePreserving_neg (volume : Measure P)).measure_preimage triangle_closed.measurableSet.nullMeasurableSet

/-- At the edge midpoint the two original triangles partition the hull
apart from their shared zero-area base. -/
theorem midpoint_partition : H (1/2) = T ∪ reflected (1/2) '' T := by
  apply Subset.antisymm ?_ (subset_convexHull ℝ _)
  change H (1/2) ⊆ _
  rw [exact_parallelogram]
  rintro _ ⟨z,hz,rfl⟩
  have h0 : 0 ≤ z 0 := hz.1 0
  have h1 : z 0 ≤ 1 := hz.2 0
  have h2 : 0 ≤ z 1 := hz.1 1
  have h3 : z 1 ≤ 1 := hz.2 1
  have he : chart (1/2) z = ![z 0-z 1,z 1] := by
    ext i; fin_cases i <;> norm_num [chart,left,right]
  rw [he]
  by_cases h : z 1 ≤ z 0
  · left
    change 0 ≤ z 0-z 1 ∧ 0 ≤ z 1 ∧ z 0-z 1+z 1 ≤ 1
    exact ⟨by linarith, h2, by linarith⟩
  · right
    refine ⟨![z 1-z 0,1-z 1], ?_, ?_⟩
    · change 0 ≤ z 1-z 0 ∧ 0 ≤ 1-z 1 ∧ z 1-z 0+(1-z 1) ≤ 1
      exact ⟨by linarith, by linarith, by linarith⟩
    · ext i; fin_cases i <;> norm_num [reflected,anchor]

theorem midpoint_overlap_null : volume (T ∩ reflected (1/2) '' T) = 0 := by
  let L : P →ₗ[ℝ] ℝ := LinearMap.proj 0
  have htop : L.ker ≠ ⊤ := by
    intro h
    have hh : (![1,0] : P) ∈ L.ker := by rw [h]; trivial
    change (1 : ℝ) = 0 at hh
    norm_num at hh
  have hn : volume (L.ker : Set P) = 0 := Measure.addHaar_submodule volume L.ker htop
  apply measure_mono_null _ hn
  rintro p ⟨hp,⟨q,hq,rfl⟩⟩
  have hp0 : 0 ≤ reflected (1/2) q 0 := hp.1
  have hq0 : 0 ≤ q 0 := hq.1
  change reflected (1/2) q 0 = 0
  simp [reflected,anchor] at hp0 ⊢
  linarith

theorem triangle_volume : volume T = ENNReal.ofReal (1/2) := by
  have h := measure_union_add_inter' triangle_closed.measurableSet (reflected (1/2) '' T)
    (μ := (volume : Measure P))
  rw [← midpoint_partition, midpoint_overlap_null, add_zero, reflected_volume, hull_volume] at h
  have hh : (1 : ENNReal) = volume T + volume T := by simpa using h
  have hf : volume T ≠ ⊤ := by
    intro ht; rw [ht] at hh; simp at hh
  have ht := congrArg ENNReal.toReal hh
  rw [ENNReal.toReal_add hf hf, ENNReal.toReal_one] at ht
  rw [← ENNReal.ofReal_toReal hf]
  congr 1
  linarith

def e : E ≃L[ℝ] P := EuclideanSpace.equiv (Fin 2) ℝ
def Te : Set E := e ⁻¹' T
def anchorE (t : ℝ) : E := e.symm (anchor t)

theorem Te_volume : volume Te = ENNReal.ofReal (1/2) := by
  change volume ((WithLp.ofLp : E → P) ⁻¹' T) = _
  rw [(PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage triangle_closed.measurableSet.nullMeasurableSet,
    triangle_volume]

theorem Te_boundary (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    anchorE t ∈ frontier Te := by
  have hc : IsClosed Te := triangle_closed.preimage e.continuous
  rw [frontier,hc.closure_eq]
  refine ⟨?_, ?_⟩
  · change e (e.symm (anchor t)) ∈ T
    rw [e.apply_symm_apply]
    simp [T,anchor,ht0,ht1]
  · intro h
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at h
    obtain ⟨r,hr,hball⟩ := h
    let q : E := anchorE t - (r/2) • EuclideanSpace.single 0 1
    have hq : q ∈ Te := by
      apply hball
      change dist (anchorE t - (r/2) • EuclideanSpace.single 0 1) (anchorE t) < r
      rw [dist_eq_norm]
      rw [show anchorE t - (r/2) • EuclideanSpace.single 0 1 - anchorE t =
        -((r/2) • EuclideanSpace.single 0 1) by abel]
      rw [norm_neg,norm_smul,PiLp.norm_single,norm_one,mul_one,Real.norm_eq_abs,abs_of_pos (by linarith)]
      linarith
    have hh : 0 ≤ e q 0 := hq.1
    change 0 ≤ q 0 at hh
    have h0 : (anchorE t) 0 = 0 := by rfl
    simp [q,h0] at hh
    linarith

theorem e_image_Te : e '' Te = T := e.surjective.image_preimage T

theorem e_image_hull (t : ℝ) :
    e '' convexHull ℝ (Te ∪ (fun p => (2 : ℝ) • anchorE t - p) '' Te) = H t := by
  change e.toLinearMap '' convexHull ℝ _ = _
  rw [e.toLinearMap.image_convexHull]
  change convexHull ℝ (e '' (Te ∪ _)) = _
  rw [Set.image_union, e_image_Te]
  unfold H
  congr 2
  rw [← e_image_Te, Set.image_image, Set.image_image]
  congr 1

theorem Te_f_volume (t : ℝ) : OMA.S_mo_286244.f Te (anchorE t) =
    ENNReal.ofReal (1+|2*t-1|) := by
  let m : E ≃ᵐ P := (MeasurableEquiv.toLp 2 P).symm
  have h := OMA.P_mo_286244.vol_image_equiv m (PiLp.volume_preserving_ofLp (Fin 2))
    (convexHull ℝ (Te ∪ (fun p => (2 : ℝ) • anchorE t - p) '' Te))
  change volume (e '' convexHull ℝ (Te ∪ (fun p => (2 : ℝ) • anchorE t - p) '' Te)) =
    OMA.S_mo_286244.f Te (anchorE t) at h
  rw [e_image_hull,hull_volume] at h
  exact h.symm

/-- Every volume-one affine image of the standard nondegenerate triangle
has the same exact edge formula in its original affine parameter. -/
theorem normalized_triangle_edge (A : E ≃ᵃ[ℝ] E) (hvol : volume (A '' Te) = 1) (t : ℝ) :
    OMA.S_mo_286244.f (A '' Te) (A (anchorE t)) = ENNReal.ofReal (2+2*|2*t-1|) := by
  have h := EllipsoidBoundary.affine_volume A Te
  rw [hvol,Te_volume, ← ENNReal.ofReal_mul (abs_nonneg _)] at h
  have hreal := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_one, ENNReal.toReal_ofReal (mul_nonneg (abs_nonneg _) (by norm_num))] at hreal
  have hd : |LinearMap.det A.linear.toLinearMap| = 2 := by linarith
  rw [EllipsoidBoundary.f_transport,Te_f_volume,hd,← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

theorem normalized_triangle_not_constant (A : E ≃ᵃ[ℝ] E) (hvol : volume (A '' Te) = 1) :
    ¬ ∃ c, ∀ x ∈ frontier (A '' Te), OMA.S_mo_286244.f (A '' Te) x = c := by
  rintro ⟨c,hc⟩
  have h0 : A (anchorE 0) ∈ frontier (A '' Te) := by
    rw [← EllipsoidBoundary.frontier_transport]; exact ⟨_,Te_boundary 0 (by norm_num) (by norm_num),rfl⟩
  have hm : A (anchorE (1/2)) ∈ frontier (A '' Te) := by
    rw [← EllipsoidBoundary.frontier_transport]; exact ⟨_,Te_boundary _ (by norm_num) (by norm_num),rfl⟩
  have hp := (hc _ h0).trans (hc _ hm).symm
  rw [normalized_triangle_edge A hvol, normalized_triangle_edge A hvol] at hp
  norm_num at hp

#print axioms triangle_closed
#print axioms reflection_involution
#print axioms reflected_eq_preimage
#print axioms reflected_closed
#print axioms reflected_volume
#print axioms midpoint_partition
#print axioms midpoint_overlap_null
#print axioms triangle_volume
#print axioms Te_volume
#print axioms Te_boundary
#print axioms e_image_hull
#print axioms Te_f_volume
#print axioms normalized_triangle_edge
#print axioms normalized_triangle_not_constant
end EllipsoidBoundary.Triangle
