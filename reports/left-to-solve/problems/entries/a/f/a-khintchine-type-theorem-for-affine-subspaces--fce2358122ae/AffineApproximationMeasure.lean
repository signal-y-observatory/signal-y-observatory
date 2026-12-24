import AffineApproximationSeries
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Data.PNat.Equiv
import Mathlib.Data.PNat.Basic

/-! Rational graph-chart null-set transport.
The classical simultaneous Khintchine divergence theorem is a named
hypothesis, not an axiom or an internally established result. The graph
map, intrinsic dimension, integer witness transfer and exceptional-set
inclusion are proved against the original Euclidean coordinates. -/
namespace SignalY.AffineApproximation
open Finset Set MeasureTheory
open scoped BigOperators NNReal
noncomputable section

def unboundedHits {ι : Type*} (x : ι → ℝ) (ψ : ℕ → ℝ) : Prop :=
  ∀ N : ℕ, ∃ q : ℕ, N < q ∧ hit x q (ψ q)

/-- The classical analytic input on ordinary finite coordinate space.
It uses Lebesgue measure, positive denominators and simultaneous strict error. -/
def ClassicalKhintchine (m : ℕ) : Prop :=
  ∀ φ : ℕ → ℝ, (∀ q, 0 < q → 0 < φ q) → PositiveAntitone φ →
    ¬ Summable (fun q : ℕ => (φ (q+1))^m) →
    volume {u : Fin m → ℝ | ¬ unboundedHits u φ} = 0

/-- All ambient coordinate addresses are kept by an explicit equivalence. -/
def graphLinearCoordinates {m n d : ℕ} (M : Fin n → Fin m → ℝ)
    (e : Fin m ⊕ Fin n ≃ Fin d) : (Fin m → ℝ) →ₗ[ℝ] (Fin d → ℝ) where
  toFun u := fun k => Sum.elim u (linear M u) (e.symm k)
  map_add' u v := by
    funext k
    change Sum.elim (u+v) (linear M (u+v)) (e.symm k) =
      Sum.elim u (linear M u) (e.symm k) + Sum.elim v (linear M v) (e.symm k)
    cases h : e.symm k with
    | inl i => rfl
    | inr j =>
      simp [linear, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c u := by
    funext k
    change Sum.elim (c • u) (linear M (c • u)) (e.symm k) =
      c * Sum.elim u (linear M u) (e.symm k)
    cases h : e.symm k with
    | inl i => rfl
    | inr j =>
      change linear M (fun i => c * u i) j = c * linear M u j
      exact linear_scale M u c j

def graphLinearEuclidean {m n d : ℕ} (M : Fin n → Fin m → ℝ)
    (e : Fin m ⊕ Fin n ≃ Fin d) : (Fin m → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm.toLinearEquiv.toLinearMap.comp (graphLinearCoordinates M e)

def graphOffset {m n d : ℕ} (b : Fin n → ℝ) (e : Fin m ⊕ Fin n ≃ Fin d) :
    EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm (fun k => Sum.elim (fun _ => 0) b (e.symm k))

def graphEuclidean {m n d : ℕ} (M : Fin n → Fin m → ℝ) (b : Fin n → ℝ)
    (e : Fin m ⊕ Fin n ≃ Fin d) (u : Fin m → ℝ) : EuclideanSpace ℝ (Fin d) :=
  graphLinearEuclidean M e u + graphOffset b e

theorem graph_coordinate {m n d : ℕ} (M : Fin n → Fin m → ℝ) (b : Fin n → ℝ)
    (e : Fin m ⊕ Fin n ≃ Fin d) (u : Fin m → ℝ) (k : Fin d) :
    graphEuclidean M b e u k = graphPoint M b u (e.symm k) := by
  change Sum.elim u (linear M u) (e.symm k) +
    Sum.elim (fun _ => 0) b (e.symm k) = Sum.elim u (fun j => linear M u j+b j) (e.symm k)
  cases h : e.symm k <;> simp

theorem graph_linear_injective {m n d : ℕ} (M : Fin n → Fin m → ℝ)
    (e : Fin m ⊕ Fin n ≃ Fin d) :
    Function.Injective (graphLinearEuclidean M e) := by
  intro u v h
  funext i
  have hi := congrArg (fun x : EuclideanSpace ℝ (Fin d) => x (e (Sum.inl i))) h
  change Sum.elim u (linear M u) (e.symm (e (Sum.inl i))) =
    Sum.elim v (linear M v) (e.symm (e (Sum.inl i))) at hi
  simpa using hi

theorem graph_euclidean_injective {m n d : ℕ} (M : Fin n → Fin m → ℝ) (b : Fin n → ℝ)
    (e : Fin m ⊕ Fin n ≃ Fin d) :
    Function.Injective (graphEuclidean M b e) := by
  intro u v h
  exact graph_linear_injective M e (add_right_cancel h)

def graphSubspace {m n d : ℕ} (M : Fin n → Fin m → ℝ) (b : Fin n → ℝ)
    (e : Fin m ⊕ Fin n ≃ Fin d) : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)) :=
  AffineSubspace.mk' (graphOffset b e) (LinearMap.range (graphLinearEuclidean M e))

theorem graph_subspace_carrier {m n d : ℕ} (M : Fin n → Fin m → ℝ) (b : Fin n → ℝ)
    (e : Fin m ⊕ Fin n ≃ Fin d) :
    (graphSubspace M b e : Set (EuclideanSpace ℝ (Fin d))) = Set.range (graphEuclidean M b e) := by
  ext x
  change x - graphOffset b e ∈ LinearMap.range (graphLinearEuclidean M e) ↔
    ∃ u, graphLinearEuclidean M e u + graphOffset b e = x
  constructor
  · rintro ⟨u,hu⟩
    exact ⟨u, by rw [hu, sub_add_cancel]⟩
  · rintro ⟨u,rfl⟩
    exact ⟨u, by simp⟩

theorem graph_subspace_dimension {m n d : ℕ} (M : Fin n → Fin m → ℝ) (b : Fin n → ℝ)
    (e : Fin m ⊕ Fin n ≃ Fin d) :
    Module.finrank ℝ (graphSubspace M b e).direction = m := by
  unfold graphSubspace
  rw [AffineSubspace.direction_mk', LinearMap.finrank_range_of_inj (graph_linear_injective M e)]
  simp

theorem ambient_dimension {m n d : ℕ} (e : Fin m ⊕ Fin n ≃ Fin d) : m+n = d := by
  simpa using Fintype.card_congr e

theorem graph_lipschitz {m n d : ℕ} (M : Fin n → Fin m → ℝ) (b : Fin n → ℝ)
    (e : Fin m ⊕ Fin n ≃ Fin d) :
    ∃ K : ℝ≥0, LipschitzWith K (graphEuclidean M b e) := by
  let L := (graphLinearEuclidean M e).toContinuousLinearMap
  refine ⟨‖L‖₊, ?_⟩
  rw [lipschitzWith_iff_dist_le_mul]
  intro u v
  change dist (L u + graphOffset b e) (L v + graphOffset b e) ≤ _
  rw [dist_add_right]
  exact (lipschitzWith_iff_dist_le_mul.mp L.lipschitz) u v

theorem graph_null_image {m n d : ℕ} (M : Fin n → Fin m → ℝ) (b : Fin n → ℝ)
    (e : Fin m ⊕ Fin n ≃ Fin d) (S : Set (Fin m → ℝ)) (hS : volume S = 0) :
    Measure.hausdorffMeasure (m : ℝ) (graphEuclidean M b e '' S) = 0 := by
  obtain ⟨K,hK⟩ := graph_lipschitz M b e
  have hvol : Measure.hausdorffMeasure (m : ℝ) S = 0 := by
    have h := (hausdorffMeasure_pi_real (ι := Fin m))
    simpa using (congrArg (fun μ : Measure (Fin m → ℝ) => μ S) h).trans hS
  have hbound := hK.hausdorffMeasure_image_le (Nat.cast_nonneg m) S
  rw [hvol, mul_zero] at hbound
  exact le_antisymm hbound bot_le

theorem graph_hits_reindex {m n d : ℕ} (M : Fin n → Fin m → ℝ) (b : Fin n → ℝ)
    (e : Fin m ⊕ Fin n ≃ Fin d) (u : Fin m → ℝ) (ψ : ℕ → ℝ) :
    unboundedHits (fun k => graphEuclidean M b e u k) ψ ↔
    unboundedHits (graphPoint M b u) ψ := by
  have he : ∀ q ε, hit (fun k => graphEuclidean M b e u k) q ε ↔
      hit (graphPoint M b u) q ε := by
    intro q ε
    have hh : (fun k => graphEuclidean M b e u k) =
      fun k => graphPoint M b u (e.symm k) := funext (graph_coordinate M b e u)
    rw [hh]
    exact hit_reindex e (graphPoint M b u) q ε
  constructor
  · intro h N
    obtain ⟨q,hq,hp⟩ := h N
    exact ⟨q,hq,(he q _).mp hp⟩
  · intro h N
    obtain ⟨q,hq,hp⟩ := h N
    exact ⟨q,hq,(he q _).mpr hp⟩

/-- The only analytic hypothesis remaining is classical Khintchine in m
dimensions. The actual exceptional set in the original affine graph is
contained in the Lipschitz image of the null parameter exceptional set. -/
theorem rational_graph_null {m n d : ℕ}
    (M : Fin n → Fin m → ℝ) (b : Fin n → ℝ) (e : Fin m ⊕ Fin n ≃ Fin d)
    (hmetric : ClassicalKhintchine m)
    (hM : ∀ j i, ∃ k : ℕ, 0 < k ∧ ∃ a : ℤ, (k : ℝ) * M j i = a)
    (hb : ∀ j, ∃ k : ℕ, 0 < k ∧ ∃ a : ℤ, (k : ℝ) * b j = a)
    (ψ : ℕ → ℝ) (hψ : ∀ q, 0 < q → 0 < ψ q) (hm : PositiveAntitone ψ)
    (hd : ¬ Summable (fun q : ℕ => (ψ (q+1))^d)) :
    Measure.hausdorffMeasure (Module.finrank ℝ (graphSubspace M b e).direction : ℝ)
      {x ∈ (graphSubspace M b e : Set (EuclideanSpace ℝ (Fin d))) |
        ¬ unboundedHits (fun k => x k) ψ} = 0 := by
  rw [graph_subspace_dimension, graph_subspace_carrier]
  obtain ⟨K,T,β,hK,hT,hβ⟩ := rational_chart_witness M b hM hb
  have hdim := ambient_dimension e
  have hd' : ¬ Summable (fun q : ℕ => (ψ (q+1))^(m+n)) := by simpa [hdim] using hd
  have hdiv : Diverges (fun q => (ψ q)^(m+n)) :=
    (diverges_iff_not_summable _ (fun q hq => pow_nonneg (hψ q hq).le _)).mpr hd'
  let φ := parameterTolerance ψ K (chartCost K T)
  obtain ⟨hφ,hφm,hφd,htransfer⟩ := rational_parameter_reduction M b K hK T β hT hβ ψ hψ hm hdiv
  have hsum : ¬ Summable (fun q : ℕ => (φ (q+1))^m) :=
    (diverges_iff_not_summable _ (fun q hq => pow_nonneg (hφ q hq).le _)).mp hφd
  have hz : volume {u : Fin m → ℝ | ¬ unboundedHits u φ} = 0 :=
    hmetric φ hφ hφm hsum
  have hbad : {x ∈ Set.range (graphEuclidean M b e) | ¬ unboundedHits (fun k => x k) ψ} ⊆
      graphEuclidean M b e '' {u : Fin m → ℝ | ¬ unboundedHits u φ} := by
    rintro x ⟨⟨u,rfl⟩,hx⟩
    refine ⟨u,?_,rfl⟩
    intro hu
    exact hx ((graph_hits_reindex M b e u ψ).mpr (htransfer u hu))
  exact le_antisymm ((measure_mono hbad).trans (le_of_eq (graph_null_image M b e _ hz))) bot_le


/-- Extend a positive-denominator function only for the convenience of
ordinary natural-number indexing. Its value at zero is never used. -/
def extendPositive (ψ : ℕ+ → ℝ) (q : ℕ) : ℝ :=
  if h : 0 < q then ψ ⟨q,h⟩ else ψ 1

theorem extend_at_positive (ψ : ℕ+ → ℝ) (q : ℕ+) :
    extendPositive ψ q = ψ q := by
  rw [extendPositive, dif_pos q.pos]
  apply congrArg ψ
  exact PNat.coe_inj.mp rfl

theorem extend_pos (ψ : ℕ+ → ℝ) (hψ : ∀ q, 0 < ψ q) :
    ∀ q, 0 < q → 0 < extendPositive ψ q := by
  intro q hq
  rw [extendPositive, dif_pos hq]
  exact hψ _

theorem extend_antitone (ψ : ℕ+ → ℝ) (hm : Antitone ψ) :
    PositiveAntitone (extendPositive ψ) := by
  intro a b ha hab
  have hb : 0 < b := ha.trans_le hab
  simp only [extendPositive, dif_pos ha, dif_pos hb]
  exact hm ((PNat.coe_le_coe ⟨a,ha⟩ ⟨b,hb⟩).mp hab)

def approximablePNat {ι : Type*} (ψ : ℕ+ → ℝ) (x : ι → ℝ) : Prop :=
  {q : ℕ+ | ∃ p : ι → ℤ, ∀ i, |((q : ℕ) : ℝ) * x i - (p i : ℝ)| < ψ q}.Infinite

theorem positive_hits_iff {ι : Type*} (ψ : ℕ+ → ℝ) (x : ι → ℝ) :
    unboundedHits x (extendPositive ψ) ↔ approximablePNat ψ x := by
  let S : Set ℕ+ := {q | hit x q (ψ q)}
  change unboundedHits x (extendPositive ψ) ↔ S.Infinite
  have hinj : Set.InjOn (fun q : ℕ+ => (q : ℕ)) S := by
    intro a _ b _ h
    exact PNat.coe_inj.mp h
  rw [← Set.infinite_image_iff hinj, Set.infinite_iff_exists_gt]
  constructor
  · intro hu N
    obtain ⟨q,hq,hp⟩ := hu N
    let q' : ℕ+ := ⟨q, Nat.zero_lt_of_lt hq⟩
    refine ⟨q, ⟨q', ?_, rfl⟩, hq⟩
    change hit x (q' : ℕ) (extendPositive ψ q') at hp
    rw [extend_at_positive] at hp
    exact hp
  · intro h N
    obtain ⟨Q, ⟨q,hq,rfl⟩, hlt⟩ := h N
    refine ⟨q,hlt,?_⟩
    rw [extend_at_positive]
    exact hq

theorem positive_series_iff (ψ : ℕ+ → ℝ) (d : ℕ) :
    Summable (fun q : ℕ => (extendPositive ψ (q+1))^d) ↔
      Summable (fun q : ℕ+ => (ψ q)^d) := by
  have h := (Equiv.pnatEquivNat.symm.summable_iff (f := fun q : ℕ+ => (ψ q)^d))
  have he : (fun q : ℕ => (extendPositive ψ (q+1))^d) =
      (fun q : ℕ+ => (ψ q)^d) ∘ Equiv.pnatEquivNat.symm := by
    funext q
    change (extendPositive ψ (q+1))^d = (ψ q.succPNat)^d
    rw [← extend_at_positive ψ q.succPNat, Nat.succPNat_coe]
  rwa [he]

/-- The catalog's exact positive-denominator and Euclidean-space conclusion
for a subspace presented by a rational graph in its original coordinates.
Classical simultaneous Khintchine is the only named analytic input. -/
theorem rational_graph_catalog_null {m n d : ℕ}
    (M : Fin n → Fin m → ℝ) (b : Fin n → ℝ) (e : Fin m ⊕ Fin n ≃ Fin d)
    (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))
    (hL : L = graphSubspace M b e) (hpos : 0 < Module.finrank ℝ L.direction)
    (hclassical : ∀ k : ℕ, 0 < k → ClassicalKhintchine k)
    (hM : ∀ j i, ∃ k : ℕ, 0 < k ∧ ∃ a : ℤ, (k : ℝ) * M j i = a)
    (hb : ∀ j, ∃ k : ℕ, 0 < k ∧ ∃ a : ℤ, (k : ℝ) * b j = a)
    (ψ : ℕ+ → ℝ) (hψ : ∀ q, 0 < ψ q) (hm : Antitone ψ)
    (hd : ¬ Summable (fun q : ℕ+ => (ψ q)^d)) :
    Measure.hausdorffMeasure (Module.finrank ℝ L.direction : ℝ)
      {x ∈ (L : Set (EuclideanSpace ℝ (Fin d))) | ¬ approximablePNat ψ (fun i => x i)} = 0 := by
  subst L
  have hmp : 0 < m := by simpa [graph_subspace_dimension] using hpos
  have hnon : ¬ Summable (fun q : ℕ => (extendPositive ψ (q+1))^d) :=
    fun h => hd ((positive_series_iff ψ d).mp h)
  have hz := rational_graph_null M b e (hclassical m hmp) hM hb (extendPositive ψ)
    (extend_pos ψ hψ) (extend_antitone ψ hm) hnon
  simp only [positive_hits_iff] at hz
  exact hz

end
end SignalY.AffineApproximation

#print axioms SignalY.AffineApproximation.graph_coordinate
#print axioms SignalY.AffineApproximation.graph_linear_injective
#print axioms SignalY.AffineApproximation.graph_euclidean_injective
#print axioms SignalY.AffineApproximation.graph_subspace_carrier
#print axioms SignalY.AffineApproximation.graph_subspace_dimension
#print axioms SignalY.AffineApproximation.ambient_dimension
#print axioms SignalY.AffineApproximation.graph_lipschitz
#print axioms SignalY.AffineApproximation.graph_null_image
#print axioms SignalY.AffineApproximation.graph_hits_reindex
#print axioms SignalY.AffineApproximation.rational_graph_null

#print axioms SignalY.AffineApproximation.extend_at_positive
#print axioms SignalY.AffineApproximation.extend_pos
#print axioms SignalY.AffineApproximation.extend_antitone
#print axioms SignalY.AffineApproximation.positive_hits_iff
#print axioms SignalY.AffineApproximation.positive_series_iff
#print axioms SignalY.AffineApproximation.rational_graph_catalog_null
