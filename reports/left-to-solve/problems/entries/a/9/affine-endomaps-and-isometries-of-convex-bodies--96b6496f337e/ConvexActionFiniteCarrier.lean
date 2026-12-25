import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Topology.MetricSpace.Equicontinuity
import ConvexActionJoin

open Set

namespace ConvexAction

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A map of the original carrier preserving all two-point convex combinations. -/
def PreservesCarrierComb (B : Set V) (f : B → B) : Prop :=
  ∀ (x y z : B) (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
    (z : V) = a • (x : V) + b • (y : V) →
    (f z : V) = a • (f x : V) + b • (f y : V)

/-- A scaled displacement in the same carrier remains scaled under every affine map.
The equal convex combinations give the witness without extending the map outside B. -/
theorem carrier_scaled_difference {B : Set V} (hB : Convex ℝ B)
    {f : B → B} (hf : PreservesCarrierComb B f) (c x y w : B)
    (t : ℝ) (ht : 0 ≤ t)
    (hw : (w : V) = (c : V) + t • ((y : V) - (x : V))) :
    (f w : V) - (f c : V) = t • ((f y : V) - (f x : V)) := by
  let a : ℝ := 1 / (1 + t)
  let b : ℝ := t / (1 + t)
  have hden : 0 < 1 + t := by linarith
  have ha : 0 ≤ a := div_nonneg zero_le_one hden.le
  have hb : 0 ≤ b := div_nonneg ht hden.le
  have hab : a + b = 1 := by dsimp [a, b]; field_simp [hden.ne']
  have hbt : b = a * t := by dsimp [a,b]; ring
  let z : B := ⟨a • (c : V) + b • (y : V), hB c.property y.property ha hb hab⟩
  have hz : (z : V) = a • (w : V) + b • (x : V) := by
    change a • (c : V) + b • (y : V) = a • (w : V) + b • (x : V)
    simp only [hw, hbt, smul_add, smul_sub, smul_smul]
    abel
  have h1 := hf c y z a b ha hb hab rfl
  have h2 := hf w x z a b ha hb hab hz
  have h := h1.symm.trans h2
  have haa : (1+t) * a = 1 := by dsimp [a]; field_simp [hden.ne']
  have hbb : (1+t) * b = t := by dsimp [b]; field_simp [hden.ne']
  have hs := congrArg (fun v : V => (1+t) • v) h
  simp only [smul_add, smul_smul, haa, hbb, one_smul] at hs
  calc
    (f w : V) - (f c : V) = ((f w : V) + t • (f x : V)) - (f c : V) - t • (f x : V) := by abel
    _ = ((f c : V) + t • (f y : V)) - (f c : V) - t • (f x : V) := by rw [← hs]
    _ = t • ((f y : V) - (f x : V)) := by rw [smul_sub]; abel

/-- Finite dimensionality supplies a relative ball even when B has empty ambient interior. -/
theorem carrier_relative_ball [FiniteDimensional ℝ V] {B : Set V}
    (hB : Convex ℝ B) (hne : B.Nonempty) :
    ∃ (c : B) (ρ : ℝ), 0 < ρ ∧
      ∀ (v : V), v ∈ (affineSpan ℝ B).direction → ‖v‖ < ρ → (c : V) + v ∈ B := by
  obtain ⟨p, hp⟩ := hne.intrinsicInterior hB
  obtain ⟨c', hc', rfl⟩ := mem_intrinsicInterior.mp hp
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hc')
  have hc0 : c' ∈ ((↑) ⁻¹' B : Set (affineSpan ℝ B)) := interior_subset hc'
  have hc : (c' : V) ∈ B := hc0
  refine ⟨⟨c', hc⟩, ρ, hρ, ?_⟩
  intro v hv hn
  have hw : (c' : V) + v ∈ affineSpan ℝ B := by
    rw [add_comm]
    exact AffineSubspace.vadd_mem_of_mem_direction hv c'.property
  let w : affineSpan ℝ B := ⟨(c' : V) + v, hw⟩
  have hd : dist w c' < ρ := by
    change dist ((c' : V) + v) (c' : V) < ρ
    rw [dist_eq_norm]
    simpa using hn
  exact hball hd

/-- A relative ball and a carrier diameter give a common modulus for every affine self-map.
No continuity assumption, compact group, or particular action is used. -/
theorem carrier_uniformity {ι : Type} {B : Set V} (hB : Convex ℝ B)
    (hbounded : Bornology.IsBounded B) (f : ι → B → B)
    (hf : ∀ i, PreservesCarrierComb B (f i))
    (hball : ∃ (c : B) (ρ : ℝ), 0 < ρ ∧
      ∀ (v : V), v ∈ (affineSpan ℝ B).direction → ‖v‖ < ρ → (c : V) + v ∈ B) :
    UniformEquicontinuous f := by
  obtain ⟨c, ρ, hρ, hr⟩ := hball
  obtain ⟨D, hD, bound⟩ := (Metric.isBounded_iff_exists_ge 1).mp hbounded
  rw [Metric.uniformEquicontinuous_iff]
  intro ε hε
  let t : ℝ := (D + 1) / ε
  have ht : 0 < t := div_pos (by linarith) hε
  have hte : t * ε = D + 1 := by dsimp [t]; field_simp [hε.ne']
  refine ⟨ρ / t, div_pos hρ ht, ?_⟩
  intro x y hxy i
  have hv : (y : V) - (x : V) ∈ (affineSpan ℝ B).direction :=
    AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ B y.property)
      (subset_affineSpan ℝ B x.property)
  have htv : t • ((y : V) - (x : V)) ∈ (affineSpan ℝ B).direction :=
    (affineSpan ℝ B).direction.smul_mem t hv
  have hn : ‖t • ((y : V) - (x : V))‖ < ρ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, ← dist_eq_norm, dist_comm]
    rw [mul_comm]
    exact (lt_div_iff₀ ht).mp hxy
  let w : B := ⟨(c : V) + t • ((y : V) - (x : V)), hr _ htv hn⟩
  have hscale := carrier_scaled_difference hB (hf i) c x y w t ht.le rfl
  have hdist : dist (f i w : V) (f i c : V) = t * dist (f i x : V) (f i y : V) := by
    rw [dist_eq_norm, hscale, norm_smul, Real.norm_eq_abs, abs_of_pos ht, ← dist_eq_norm, dist_comm]
  have hb := bound (f i w).property (f i c).property
  rw [hdist] at hb
  change dist (f i x : V) (f i y : V) < ε
  by_contra! hh
  have := mul_le_mul_of_nonneg_left hh ht.le
  linarith

theorem finite_carrier_uniformity [FiniteDimensional ℝ V] {ι : Type}
    {B : Set V} (hB : Convex ℝ B) (hc : IsCompact B) (f : ι → B → B)
    (hf : ∀ i, PreservesCarrierComb B (f i)) : UniformEquicontinuous f := by
  by_cases hne : B.Nonempty
  · exact carrier_uniformity hB hc.isBounded f hf (carrier_relative_ball hB hne)
  · rw [Metric.uniformEquicontinuous_iff]
    intro ε hε
    refine ⟨1, zero_lt_one, ?_⟩
    intro x
    exact (hne ⟨x, x.property⟩).elim

/-- The finite-dimensional carrier condition alone suffices for the original
group-action question; continuity itself follows from the shared modulus. -/
theorem finite_carrier_isometric_model {G H : Type} [Group G] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [FiniteDimensional ℝ H]
    (B : Set H) (hB : Convex ℝ B) (hc : IsCompact B) [MulAction G B]
    (ha : ∀ g : G, PreservesCarrierComb B (g • · : B → B)) :
    HasAffineIsometricModel (G := G) B := by
  have hu := finite_carrier_uniformity hB hc (fun g : G => (g • · : B → B)) ha
  let : ContinuousConstSMul G B := ⟨fun g => (hu.uniformContinuous g).continuous⟩
  exact sufficient B hB hc ha hu

#print axioms carrier_scaled_difference
#print axioms carrier_relative_ball
#print axioms carrier_uniformity
#print axioms finite_carrier_uniformity
#print axioms finite_carrier_isometric_model
end ConvexAction
