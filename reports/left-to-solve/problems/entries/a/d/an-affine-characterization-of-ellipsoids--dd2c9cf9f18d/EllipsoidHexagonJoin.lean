import EllipsoidHexagonReplay

open MeasureTheory Set
open scoped Pointwise ENNReal
noncomputable section
namespace EllipsoidBoundary

open OMA.P_mo_286244
open OMA.S_mo_286244 (f)

/-- The original reflection and its affine chart agree point by point. -/
theorem reflect_transport {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A : V ≃ᵃ[ℝ] V) (x y : V) :
    A ((2 : ℝ) • x - y) = (2 : ℝ) • A x - A y := by
  have h (p : V) : A p = A.linear p + A 0 := by
    simpa [vadd_eq_add] using A.map_vadd (0 : V) p
  rw [h ((2 : ℝ) • x - y), map_sub, map_smul, h x, h y, smul_add, two_smul, two_smul]
  abel

theorem reflected_image {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A : V ≃ᵃ[ℝ] V) (B : Set V) (x : V) :
    A '' ((fun y => (2 : ℝ) • x - y) '' B) =
      (fun y => (2 : ℝ) • A x - y) '' (A '' B) := by
  rw [Set.image_image, Set.image_image]
  congr 1
  funext y
  exact reflect_transport A x y

theorem hull_transport {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A : V ≃ᵃ[ℝ] V) (B : Set V) (x : V) :
    A '' convexHull ℝ (B ∪ (fun y => (2 : ℝ) • x - y) '' B) =
      convexHull ℝ ((A '' B) ∪ (fun y => (2 : ℝ) • A x - y) '' (A '' B)) := by
  change A.toAffineMap '' convexHull ℝ _ = _
  rw [A.toAffineMap.image_convexHull]
  change convexHull ℝ (A '' (B ∪ _)) = _
  rw [Set.image_union, reflected_image]

theorem affine_volume {n : ℕ} (A : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n))
    (B : Set (EuclideanSpace ℝ (Fin n))) :
    volume (A '' B) = ENNReal.ofReal |LinearMap.det A.linear.toLinearMap| * volume B := by
  have h : A '' B = (fun p : EuclideanSpace ℝ (Fin n) => p + A 0) '' (A.linear '' B) := by
    rw [Set.image_image]
    congr 1
    funext p
    simpa [vadd_eq_add] using A.map_vadd 0 p
  rw [h, image_add_right, measure_preimage_add_right]
  exact Measure.addHaar_image_linearMap volume A.linear.toLinearMap B

theorem f_transport {n : ℕ} (A : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n))
    (B : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    f (A '' B) (A x) = ENNReal.ofReal |LinearMap.det A.linear.toLinearMap| * f B x := by
  unfold f
  rw [← hull_transport, affine_volume]

theorem frontier_transport {n : ℕ} (A : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n))
    (B : Set (EuclideanSpace ℝ (Fin n))) :
    A '' frontier B = frontier (A '' B) :=
  A.toContinuousAffineEquiv.toHomeomorph.image_frontier B

/-- The same actual hexagon has central symmetry, not merely an abstract affine model. -/
theorem hexagon_symmetric : (fun p : E => -p) '' K = K := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact K_neg p hp
  · intro hx
    exact ⟨-x, K_neg x hx, neg_neg x⟩

theorem hexagon_constant (x : E) (hx : x ∈ frontier K) :
    f K x = ENNReal.ofReal (7 / 3) := by
  unfold f
  rw [hull_eq, vol_add_segment K K_compact K_convex _ (ne_zero_of_frontier x hx), K_volume,
    phi_range x hx, Real.volume_Icc]
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

theorem hexagon_boundary_nonempty : (frontier K).Nonempty := by
  refine ⟨(!₂[1/3, 0] : E), ?_⟩
  rw [frontier, K_closed.closure_eq]
  refine ⟨by simp [K], ?_⟩
  intro h
  have hh := interior_lt _ h
  norm_num at hh

theorem hexagon_minimum :
    sInf (f K '' frontier K) = ENNReal.ofReal (7 / 3) := by
  have h : f K '' frontier K = {ENNReal.ofReal (7 / 3)} := by
    ext a
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact Set.mem_singleton_iff.mpr (hexagon_constant x hx)
    · intro ha
      obtain ⟨x,hx⟩ := hexagon_boundary_nonempty
      exact ⟨x, hx, (hexagon_constant x hx).trans (Set.mem_singleton_iff.mp ha).symm⟩
  rw [h, sInf_singleton]

/-- This also refutes the centrally symmetric restriction in Question 1b. -/
theorem symmetric_counterexample :
    ∃ B : Set E, IsCompact B ∧ Convex ℝ B ∧ (interior B).Nonempty ∧
      volume B = 1 ∧ (fun p : E => -p) '' B = B ∧
      (∃ c, ∀ x ∈ frontier B, f B x = c) ∧ ¬ OMA.S_mo_286244.IsEllipsoid B := by
  exact ⟨K, K_compact, K_convex, K_interior, K_volume, hexagon_symmetric,
    ⟨_, hexagon_constant⟩, K_not_ellipsoid⟩

/-- In dimension two the posted ellipsoid value is 1+4/π, strictly less
than the hexagon's minimum 7/3. No numerical approximation is needed. -/
theorem hexagon_beats_ellipsoid_value :
    ENNReal.ofReal (1 + 4 / Real.pi) < sInf (f K '' frontier K) := by
  rw [hexagon_minimum, ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 7/3)]
  have hp : 3 < Real.pi := Real.pi_gt_three
  have hp0 : 0 < Real.pi := Real.pi_pos
  have h : 4 / Real.pi < (4/3 : ℝ) := (div_lt_iff₀ hp0).2 (by linarith)
  linarith

/-- Therefore the conjectured universal upper bound in Question 2 is
false already in dimension two, even in the symmetric subclass. -/
theorem planar_maxmin_disproof :
    ¬ ∀ B : Set E, IsCompact B → Convex ℝ B → (interior B).Nonempty →
      volume B = 1 → sInf (f B '' frontier B) ≤ ENNReal.ofReal (1+4/Real.pi) := by
  intro h
  exact (not_le_of_gt hexagon_beats_ellipsoid_value) (h K K_compact K_convex K_interior K_volume)

#print axioms reflect_transport
#print axioms reflected_image
#print axioms hull_transport
#print axioms affine_volume
#print axioms f_transport
#print axioms frontier_transport
#print axioms hexagon_symmetric
#print axioms hexagon_constant
#print axioms hexagon_boundary_nonempty
#print axioms hexagon_minimum
#print axioms symmetric_counterexample
#print axioms hexagon_beats_ellipsoid_value
#print axioms planar_maxmin_disproof
end EllipsoidBoundary
