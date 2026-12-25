import ConvexActionClosure
import ConvexActionUniformity
import ConvexActionReplay
import Mathlib.MeasureTheory.Function.L2Space

open MeasureTheory
namespace ConvexAction

-- Actual original affine body, rather than an arbitrary isomorphic carrier.
def HasAffineIsometricModel {G H : Type} [Group G] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (B : Set H) [MulAction G B] : Prop :=
  ∃ (Y : Type) (nY : NormedAddCommGroup Y),
    letI := nY
    ∃ (_ : InnerProductSpace ℝ Y) (_ : CompleteSpace Y) (e : B → Y),
      Continuous e ∧ Function.Injective e ∧
      (∀ (x y z : B) (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
        (z : H) = a • (x : H) + b • (y : H) →
        e z = a • e x + b • e y) ∧
      (∀ (g : G) (x y : B), dist (e (g • x)) (e (g • y)) = dist (e x) (e y))

theorem sufficient {G H : Type} [Group G] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (B : Set H)
    (hB : Convex ℝ B) (hc : IsCompact B)
    [MulAction G B] [ContinuousConstSMul G B]
    (ha : ∀ (g : G) (x y z : B) (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
      (z : H) = a • (x : H) + b • (y : H) →
      ((g • z : B) : H) = a • ((g • x : B) : H) + b • ((g • y : B) : H))
    (hu : UniformEquicontinuous (fun g : G => (g • · : B → B))) :
    HasAffineIsometricModel (G := G) B := by
  let : CompactSpace B := isCompact_iff_compactSpace.mp hc
  let : SecondCountableTopology B := UniformSpace.secondCountable_of_separable B
  let K := actionClosure (X := B) (G := G)
  let : CompactSpace K := isCompact_iff_compactSpace.mp (action_closure_compact hu)
  let : SecondCountableTopology K := by
    change SecondCountableTopology {u : (End B)ˣ // u ∈ K}
    exact Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : MeasurableSpace K := borel K
  let : BorelSpace K := ⟨rfl⟩
  have hAffK : ∀ (g : K) (x y z : B) (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
      (z : H) = a • (x : H) + b • (y : H) →
      ((g • z : B) : H) = a • ((g • x : B) : H) + b • ((g • y : B) : H) :=
    fun g x y z a b ha0 hb0 hab hz =>
      closure_affine (G := G) ((↑) : B → H) continuous_subtype_val ha g x y z a b ha0 hb0 hab hz
  obtain ⟨e, he, hi, haf, hiso⟩ := catalog_solution (G := K) (H := H) B hB hc hAffK
  refine ⟨Lp H 2 (Measure.haar : Measure K), inferInstance, inferInstance,
    inferInstance, e, he, hi, haf, ?_⟩
  intro g x y
  exact hiso (liftAction (X := B) g) x y

theorem characterization {G H : Type} [Group G] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (B : Set H)
    (hB : Convex ℝ B) (hc : IsCompact B)
    [MulAction G B] [ContinuousConstSMul G B]
    (ha : ∀ (g : G) (x y z : B) (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
      (z : H) = a • (x : H) + b • (y : H) →
      ((g • z : B) : H) = a • ((g • x : B) : H) + b • ((g • y : B) : H)) :
    HasAffineIsometricModel (G := G) B ↔
      UniformEquicontinuous (fun g : G => (g • · : B → B)) := by
  constructor
  · rintro ⟨Y, nY, iY, cY, e, he, hi, haf, hiso⟩
    let : CompactSpace B := isCompact_iff_compactSpace.mp hc
    rw [Metric.uniformEquicontinuous_iff]
    intro ε hε
    obtain ⟨δ, hδ, hh⟩ := uniformity_necessary (fun g : G => (g • · : B → B)) e he hi hiso ε hε
    exact ⟨δ, hδ, fun x y hxy g => hh g x y hxy⟩
  · exact sufficient B hB hc ha

theorem characterization_equicontinuous {G H : Type} [Group G] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (B : Set H)
    (hB : Convex ℝ B) (hc : IsCompact B)
    [MulAction G B] [ContinuousConstSMul G B]
    (ha : ∀ (g : G) (x y z : B) (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
      (z : H) = a • (x : H) + b • (y : H) →
      ((g • z : B) : H) = a • ((g • x : B) : H) + b • ((g • y : B) : H)) :
    HasAffineIsometricModel (G := G) B ↔
      Equicontinuous (fun g : G => (g • · : B → B)) := by
  let : CompactSpace B := isCompact_iff_compactSpace.mp hc
  exact (characterization B hB hc ha).trans
    ⟨UniformEquicontinuous.equicontinuous, CompactSpace.uniformEquicontinuous_of_equicontinuous⟩

#print axioms sufficient
#print axioms characterization
#print axioms characterization_equicontinuous
end ConvexAction
