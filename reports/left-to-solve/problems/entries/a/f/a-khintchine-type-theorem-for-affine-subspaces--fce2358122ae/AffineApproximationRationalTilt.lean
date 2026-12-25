import AffineApproximationMeasure

/-! A rational tilt may be removed even when the affine offset is irrational.
The coordinate-subspace divergence theorem is an explicit analytic input.
Its original ambient exponent is retained, and the affine offset is not
replaced by a rational or independently approximated at another denominator. -/
namespace SignalY.AffineApproximation
open Finset Set MeasureTheory
open scoped BigOperators NNReal
noncomputable section

def coordinatePoint {m n : ℕ} (b : Fin n → ℝ) (u : Fin m → ℝ) :
    Fin m ⊕ Fin n → ℝ := Sum.elim u b

def tiltNumerator {m n : ℕ} (K : ℕ) (T : Fin n → Fin m → ℤ)
    (a : Fin m → ℤ) (c : Fin n → ℤ) : Fin m ⊕ Fin n → ℤ :=
  Sum.elim (fun i => (K : ℤ) * a i)
    (fun j => (∑ i, T j i * a i) + (K : ℤ) * c j)

theorem tilt_front_exact {m n : ℕ} (M : Fin n → Fin m → ℝ) (b : Fin n → ℝ)
    (K q : ℕ) (T : Fin n → Fin m → ℤ)
    (u : Fin m → ℝ) (a : Fin m → ℤ) (c : Fin n → ℤ) (i : Fin m) :
    ((K*q : ℕ) : ℝ) * graphPoint M b u (Sum.inl i) -
      (tiltNumerator K T a c (Sum.inl i) : ℝ) =
      (K : ℝ) * residual q u a i := by
  change ((K*q : ℕ) : ℝ) * u i - (((K : ℤ) * a i : ℤ) : ℝ) = _
  unfold residual
  push_cast
  ring

/-- The offset retains its genuine integer approximation error, unlike
the fully rational graph branch where an offset numerator cancels exactly. -/
theorem tilt_row_exact {m n : ℕ} (M : Fin n → Fin m → ℝ) (b : Fin n → ℝ)
    (K q : ℕ) (T : Fin n → Fin m → ℤ)
    (hM : ∀ j i, (K : ℝ) * M j i = T j i)
    (u : Fin m → ℝ) (a : Fin m → ℤ) (c : Fin n → ℤ) (j : Fin n) :
    ((K*q : ℕ) : ℝ) * graphPoint M b u (Sum.inr j) -
      (tiltNumerator K T a c (Sum.inr j) : ℝ) =
      linear (fun j i => (T j i : ℝ)) (residual q u a) j +
        (K : ℝ) * residual q b c j := by
  change ((K*q : ℕ) : ℝ) * (linear M u j+b j) -
    (((∑ i, T j i * a i) + (K : ℤ)*c j : ℤ) : ℝ) = _
  push_cast
  unfold residual
  rw [linear_sub, linear_scale]
  change (K : ℝ) * (q : ℝ) * (linear M u j+b j) -
    (linear (fun j i => (T j i : ℝ)) (fun i => (a i : ℝ)) j + (K : ℝ)*(c j : ℝ)) = _
  rw [scaled_linear M K T hM u j]
  ring

theorem tilt_row_cost {m n : ℕ} (K : ℕ) (T : Fin n → Fin m → ℤ) (j : Fin n) :
    (∑ i, |(T j i : ℝ)|) + (K : ℝ) ≤ chartCost K T := by
  have hs : (∑ i, |(T j i : ℝ)|) ≤ ∑ k, ∑ i, |(T k i : ℝ)| :=
    Finset.single_le_sum (f := fun k : Fin n => ∑ i, |(T k i : ℝ)|)
      (fun k _ => Finset.sum_nonneg (fun i _ => abs_nonneg _)) (Finset.mem_univ j)
  unfold chartCost
  linarith

theorem tilt_hit_transport {m n : ℕ} (M : Fin n → Fin m → ℝ) (b : Fin n → ℝ)
    (K q : ℕ) (hK : 0 < K) (T : Fin n → Fin m → ℤ)
    (hM : ∀ j i, (K : ℝ) * M j i = T j i)
    (u : Fin m → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hu : hit (coordinatePoint b u) q (ε / (chartCost K T+1))) :
    hit (graphPoint M b u) (K*q) ε := by
  let δ := ε/(chartCost K T+1)
  have hcost := chartCost_pos K T hK
  obtain ⟨p,hp⟩ := hu
  let a : Fin m → ℤ := fun i => p (Sum.inl i)
  let c : Fin n → ℤ := fun j => p (Sum.inr j)
  have ha : ∀ i, |residual q u a i| ≤ δ := fun i => (hp (Sum.inl i)).le
  have hc : ∀ j, |residual q b c j| ≤ δ := fun j => (hp (Sum.inr j)).le
  refine ⟨tiltNumerator K T a c,?_⟩
  rintro (i|j)
  · rw [tilt_front_exact,abs_mul,abs_of_nonneg (Nat.cast_nonneg K)]
    exact (mul_le_mul_of_nonneg_left (ha i) (Nat.cast_nonneg K)).trans_lt
      (scaled_budget_lt _ _ _ hcost hε (chartCost_front K T))
  · rw [tilt_row_exact M b K q T hM u a c j]
    have hrow := linear_error_bound (fun j i => (T j i : ℝ)) (residual q u a) δ ha j
    have hoff : |(K : ℝ)*residual q b c j| ≤ (K : ℝ)*δ := by
      rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg K)]
      exact mul_le_mul_of_nonneg_left (hc j) (Nat.cast_nonneg K)
    calc
      _ ≤ |linear (fun j i => (T j i : ℝ)) (residual q u a) j| +
          |(K : ℝ)*residual q b c j| := abs_add_le _ _
      _ ≤ (∑ i, |(T j i : ℝ)|)*δ+(K : ℝ)*δ := add_le_add hrow hoff
      _ = ((∑ i, |(T j i : ℝ)|)+(K : ℝ))*δ := by ring
      _ < ε := scaled_budget_lt _ _ _ hcost hε (tilt_row_cost K T j)

theorem tilt_unbounded_transport {m n : ℕ} (M : Fin n → Fin m → ℝ) (b : Fin n → ℝ)
    (K : ℕ) (hK : 0 < K) (T : Fin n → Fin m → ℤ)
    (hM : ∀ j i, (K : ℝ) * M j i = T j i)
    (u : Fin m → ℝ) (ψ : ℕ → ℝ) (hψ : ∀ q, 0 < q → 0 < ψ q)
    (hu : unboundedHits (coordinatePoint b u) (parameterTolerance ψ K (chartCost K T))) :
    unboundedHits (graphPoint M b u) ψ := by
  intro N
  obtain ⟨q,hq,hp⟩ := hu N
  have hqpos : 0 < q := Nat.zero_lt_of_lt hq
  have hle : q ≤ K*q := by
    simpa using Nat.mul_le_mul_right q (show 1 ≤ K by omega)
  refine ⟨K*q,hq.trans_le hle,?_⟩
  apply tilt_hit_transport M b K q hK T hM u _ (hψ _ (Nat.mul_pos hK hqpos))
  exact hit_mono _ _ _ _ (min_le_right _ _) hp

/-- The theorem on the un-tilted coordinate subspace at its actual offset.
In free dimension at least two this is RSS (2016), Theorem 1; it is stated
as an explicit input rather than an unproved axiom. -/
def CoordinateKhintchine (m n : ℕ) (b : Fin n → ℝ) : Prop :=
  ∀ φ : ℕ → ℝ, (∀ q, 0 < q → 0 < φ q) → PositiveAntitone φ →
    ¬ Summable (fun q : ℕ => (φ (q+1))^(m+n)) →
    volume {u : Fin m → ℝ | ¬ unboundedHits (coordinatePoint b u) φ} = 0

theorem rational_tilt_null {m n d : ℕ}
    (M : Fin n → Fin m → ℝ) (b : Fin n → ℝ) (e : Fin m ⊕ Fin n ≃ Fin d)
    (hmetric : CoordinateKhintchine m n b)
    (hM : ∀ j i, ∃ k : ℕ, 0 < k ∧ ∃ a : ℤ, (k : ℝ)* M j i = a)
    (ψ : ℕ → ℝ) (hψ : ∀ q, 0 < q → 0 < ψ q) (hm : PositiveAntitone ψ)
    (hd : ¬ Summable (fun q : ℕ => (ψ (q+1))^d)) :
    Measure.hausdorffMeasure (Module.finrank ℝ (graphSubspace M b e).direction : ℝ)
      {x ∈ (graphSubspace M b e : Set (EuclideanSpace ℝ (Fin d))) |
        ¬ unboundedHits (fun k => x k) ψ} = 0 := by
  rw [graph_subspace_dimension,graph_subspace_carrier]
  obtain ⟨K,T,_,hK,hT,_⟩ := rational_chart_witness M (fun _ => 0) hM
    (fun _ => ⟨1, by decide, 0, by norm_num⟩)
  have hdim := ambient_dimension e
  have hd' : ¬ Summable (fun q : ℕ => (ψ (q+1))^(m+n)) := by simpa [hdim] using hd
  let φ := parameterTolerance ψ K (chartCost K T)
  have hC := chartCost_pos K T hK
  have hφ : ∀ q, 0 < q → 0 < φ q := fun q hq => tolerance_pos ψ K _ hK hC hψ hq
  have hφm : PositiveAntitone φ := tolerance_antitone ψ K _ hK hC hm
  have hφd : ¬ Summable (fun q : ℕ => (φ (q+1))^(m+n)) :=
    tolerance_not_summable ψ K (m+n) (m+n) _ hK hC le_rfl hψ hm hd'
  have hz : volume {u : Fin m → ℝ | ¬ unboundedHits (coordinatePoint b u) φ} = 0 :=
    hmetric φ hφ hφm hφd
  have hbad : {x ∈ Set.range (graphEuclidean M b e) | ¬ unboundedHits (fun k => x k) ψ} ⊆
     graphEuclidean M b e '' {u : Fin m → ℝ | ¬ unboundedHits (coordinatePoint b u) φ} := by
    rintro x ⟨⟨u,rfl⟩,hx⟩
    refine ⟨u,?_,rfl⟩
    intro hu
    exact hx ((graph_hits_reindex M b e u ψ).mpr (tilt_unbounded_transport M b K hK T hT u ψ hψ hu))
  exact le_antisymm ((measure_mono hbad).trans (le_of_eq (graph_null_image M b e _ hz))) bot_le

/-- Exact catalog positive-denominator conclusion for rational tilt and
arbitrary offset, conditional only on the corresponding coordinate theorem. -/
theorem rational_tilt_catalog_null {m n d : ℕ}
    (M : Fin n → Fin m → ℝ) (b : Fin n → ℝ) (e : Fin m ⊕ Fin n ≃ Fin d)
    (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))
    (hL : L = graphSubspace M b e)
    (hmetric : CoordinateKhintchine m n b)
    (hM : ∀ j i, ∃ k : ℕ, 0 < k ∧ ∃ a : ℤ, (k : ℝ)* M j i = a)
    (ψ : ℕ+ → ℝ) (hψ : ∀ q, 0 < ψ q) (hm : Antitone ψ)
    (hd : ¬ Summable (fun q : ℕ+ => (ψ q)^d)) :
    Measure.hausdorffMeasure (Module.finrank ℝ L.direction : ℝ)
      {x ∈ (L : Set (EuclideanSpace ℝ (Fin d))) | ¬ approximablePNat ψ (fun i => x i)} = 0 := by
  subst L
  have hnon : ¬ Summable (fun q : ℕ => (extendPositive ψ (q+1))^d) :=
    fun h => hd ((positive_series_iff ψ d).mp h)
  have hz := rational_tilt_null M b e hmetric hM (extendPositive ψ)
    (extend_pos ψ hψ) (extend_antitone ψ hm) hnon
  simp only [positive_hits_iff] at hz
  exact hz

end
end SignalY.AffineApproximation

#print axioms SignalY.AffineApproximation.tilt_front_exact
#print axioms SignalY.AffineApproximation.tilt_row_exact
#print axioms SignalY.AffineApproximation.tilt_row_cost
#print axioms SignalY.AffineApproximation.tilt_hit_transport
#print axioms SignalY.AffineApproximation.tilt_unbounded_transport
#print axioms SignalY.AffineApproximation.rational_tilt_null
#print axioms SignalY.AffineApproximation.rational_tilt_catalog_null
