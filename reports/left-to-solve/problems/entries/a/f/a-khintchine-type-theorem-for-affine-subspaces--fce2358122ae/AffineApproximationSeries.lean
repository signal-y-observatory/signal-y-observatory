import AffineApproximationRational
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Positive-series divergence through a rational graph chart.
Divergence here means unbounded ordinary partial sums over positive
denominators; for nonnegative real terms this is precisely divergence.
The classical almost-everywhere approximation theorem is a separate input. -/
namespace SignalY.AffineApproximation
open Finset
open scoped BigOperators
noncomputable section

def partialSum (f : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ i ∈ Finset.range N, f (i+1)

def Diverges (f : ℕ → ℝ) : Prop :=
  ∀ B : ℝ, ∃ N : ℕ, B < partialSum f N

def PositiveAntitone (f : ℕ → ℝ) : Prop :=
  ∀ a b : ℕ, 0 < a → a ≤ b → f b ≤ f a

theorem partial_mono_length (f : ℕ → ℝ) (hf : ∀ q, 0 < q → 0 ≤ f q)
    {N M : ℕ} (hNM : N ≤ M) : partialSum f N ≤ partialSum f M := by
  unfold partialSum
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hNM)
  intro i _ _
  exact hf _ (by omega)

theorem partial_mono_terms (f g : ℕ → ℝ) (hfg : ∀ q, 0 < q → f q ≤ g q) (N : ℕ) :
    partialSum f N ≤ partialSum g N := by
  unfold partialSum
  apply Finset.sum_le_sum
  intro i _
  exact hfg _ (by omega)

theorem diverges_of_dominates (f g : ℕ → ℝ) (hf : Diverges f)
    (hfg : ∀ q, 0 < q → f q ≤ g q) : Diverges g := by
  intro B
  obtain ⟨N,hN⟩ := hf B
  exact ⟨N,hN.trans_le (partial_mono_terms f g hfg N)⟩

theorem partial_scale (f : ℕ → ℝ) (s : ℝ) (N : ℕ) :
    partialSum (fun q => s * f q) N = s * partialSum f N := by
  unfold partialSum
  rw [Finset.mul_sum]

theorem divergence_scale (f : ℕ → ℝ) (s : ℝ) (hs : 0 < s) (hf : Diverges f) :
    Diverges (fun q => s * f q) := by
  intro B
  obtain ⟨N,hN⟩ := hf (B/s)
  refine ⟨N,?_⟩
  rw [partial_scale]
  have h := (div_lt_iff₀ hs).mp hN
  simpa [mul_comm] using h

/-- The first K terms are bounded by K*f(1). Each later block of K terms
is bounded by K times its positive left-endpoint sample f(Kq). -/
theorem block_bound (f : ℕ → ℝ) (K : ℕ) (hK : 0 < K)
    (hmono : PositiveAntitone f) (N : ℕ) :
    partialSum f (K*(N+1)) ≤ (K : ℝ) * (f 1 + partialSum (fun q => f (K*q)) N) := by
  induction N with
  | zero =>
      simp only [Nat.zero_add, mul_one, partialSum, Finset.range_zero, Finset.sum_empty, add_zero]
      calc
        (∑ i ∈ Finset.range K, f (i+1)) ≤ ∑ _i ∈ Finset.range K, f 1 := by
          apply Finset.sum_le_sum
          intro i _
          exact hmono 1 (i+1) (by decide) (by omega)
        _ = (K : ℝ)*f 1 := by simp
  | succ N ih =>
      have hs : K*(N+1+1) = K*(N+1)+K := by ring
      change partialSum f (K*(N+1+1)) ≤
        (K : ℝ) * (f 1 + partialSum (fun q => f (K*q)) (N+1))
      rw [hs]
      have hblock : (∑ i ∈ Finset.range K, f (K*(N+1)+i+1)) ≤
          (K : ℝ)*f (K*(N+1)) := by
        calc
          (∑ i ∈ Finset.range K, f (K*(N+1)+i+1)) ≤
              ∑ _i ∈ Finset.range K, f (K*(N+1)) := by
            apply Finset.sum_le_sum
            intro i _
            exact hmono _ _ (Nat.mul_pos hK (by omega)) (by omega)
          _ = (K : ℝ)*f (K*(N+1)) := by simp
      have hsum : partialSum f (K*(N+1)+K) = partialSum f (K*(N+1)) +
          ∑ i ∈ Finset.range K, f (K*(N+1)+i+1) := by
        simp only [partialSum, Finset.sum_range_add]
      rw [hsum]
      have hsample : partialSum (fun q => f (K*q)) (N+1) =
          partialSum (fun q => f (K*q)) N + f (K*(N+1)) := by
        simp [partialSum, Finset.sum_range_succ]
      rw [hsample]
      calc
        _ ≤ (K : ℝ)*(f 1 + partialSum (fun q => f (K*q)) N) +
            (K : ℝ)*f (K*(N+1)) := add_le_add ih hblock
        _ = _ := by ring

theorem divergence_multiples (f : ℕ → ℝ) (K : ℕ) (hK : 0 < K)
    (hf : ∀ q, 0 < q → 0 ≤ f q) (hmono : PositiveAntitone f)
    (hd : Diverges f) : Diverges (fun q => f (K*q)) := by
  intro B
  have hk : 0 < (K : ℝ) := Nat.cast_pos.mpr hK
  obtain ⟨N,hN⟩ := hd ((K : ℝ)*(f 1+B))
  have hle : N ≤ K*(N+1) := by
    calc
      N ≤ N+1 := Nat.le_succ N
      _ = 1*(N+1) := by simp
      _ ≤ K*(N+1) := Nat.mul_le_mul_right (N+1) (by omega)
  have h := hN.trans_le ((partial_mono_length f hf hle).trans (block_bound f K hK hmono N))
  refine ⟨N,?_⟩
  have h' := lt_of_mul_lt_mul_left h hk.le
  linarith

def parameterTolerance (ψ : ℕ → ℝ) (K : ℕ) (C : ℝ) (q : ℕ) : ℝ :=
  min 1 (ψ (K*q) / (C+1))

theorem tolerance_pos (ψ : ℕ → ℝ) (K : ℕ) (C : ℝ)
    (hK : 0 < K) (hC : 0 < C) (hψ : ∀ q, 0 < q → 0 < ψ q)
    {q : ℕ} (hq : 0 < q) : 0 < parameterTolerance ψ K C q := by
  apply lt_min (by norm_num)
  exact div_pos (hψ _ (Nat.mul_pos hK hq)) (by linarith)

theorem tolerance_antitone (ψ : ℕ → ℝ) (K : ℕ) (C : ℝ)
    (hK : 0 < K) (hC : 0 < C) (hm : PositiveAntitone ψ) :
    PositiveAntitone (parameterTolerance ψ K C) := by
  intro a b ha hab
  unfold parameterTolerance
  apply min_le_min le_rfl
  exact div_le_div_of_nonneg_right (hm _ _ (Nat.mul_pos hK ha) (Nat.mul_le_mul_left K hab)) (by linarith)

/-- A finite constant dominates the original positive tolerance on the
retained subsequence, so capping at one loses at most a fixed scale. -/
theorem tolerance_lower_bound (ψ : ℕ → ℝ) (K : ℕ) (C : ℝ)
    (hK : 0 < K) (hC : 0 < C) (hψ : ∀ q, 0 < q → 0 < ψ q)
    (hm : PositiveAntitone ψ) {q : ℕ} (hq : 0 < q) :
    ψ (K*q) / max (C+1) (ψ K) ≤ parameterTolerance ψ K C q := by
  have hA : 0 < max (C+1) (ψ K) := (show 0 < C+1 by linarith).trans_le (le_max_left _ _)
  have hqK : K ≤ K*q := by
    simpa using Nat.mul_le_mul_left K (show 1 ≤ q by omega)
  have hvalue : ψ (K*q) ≤ ψ K := hm K (K*q) hK hqK
  unfold parameterTolerance
  apply le_min
  · rw [div_le_iff₀ hA, one_mul]
    exact hvalue.trans (le_max_right _ _)
  · exact div_le_div_of_nonneg_left (hψ _ (Nat.mul_pos hK hq)).le
      (by linarith) (le_max_left _ _)

/-- Divergence is retained at the ambient exponent, through both the
subsequence and the capped rescaling. Passing to a smaller exponent
then only increases the terms because 0 < tolerance ≤ 1. -/
theorem tolerance_divergence (ψ : ℕ → ℝ) (K m D : ℕ) (C : ℝ)
    (hK : 0 < K) (hC : 0 < C) (hmD : m ≤ D)
    (hψ : ∀ q, 0 < q → 0 < ψ q) (hm : PositiveAntitone ψ)
    (hd : Diverges (fun q => (ψ q)^D)) :
    Diverges (fun q => (parameterTolerance ψ K C q)^m) := by
  let A := max (C+1) (ψ K)
  have hA : 0 < A := (show 0 < C+1 by linarith).trans_le (le_max_left _ _)
  have hnonneg : ∀ q, 0 < q → 0 ≤ (ψ q)^D := fun q hq => pow_nonneg (hψ q hq).le _
  have hmonop : PositiveAntitone (fun q => (ψ q)^D) := by
    intro a b ha hab
    exact pow_le_pow_left₀ (hψ b (ha.trans_le hab)).le (hm a b ha hab) _
  have hs := divergence_multiples (fun q => (ψ q)^D) K hK hnonneg hmonop hd
  have hscale : 0 < (A^D)⁻¹ := inv_pos.mpr (pow_pos hA _)
  have hx := divergence_scale (fun q => (ψ (K*q))^D) (A^D)⁻¹ hscale hs
  apply diverges_of_dominates _ _ hx
  intro q hq
  have hv : 0 < ψ (K*q) := hψ _ (Nat.mul_pos hK hq)
  have ht : 0 < parameterTolerance ψ K C q := tolerance_pos ψ K C hK hC hψ hq
  have ht1 : parameterTolerance ψ K C q ≤ 1 := min_le_left _ _
  have hl : ψ (K*q)/A ≤ parameterTolerance ψ K C q :=
    tolerance_lower_bound ψ K C hK hC hψ hm hq
  calc
    (A^D)⁻¹ * (ψ (K*q))^D = (ψ (K*q)/A)^D := by rw [div_pow, div_eq_mul_inv, mul_comm]
    _ ≤ (parameterTolerance ψ K C q)^D := pow_le_pow_left₀ (div_nonneg hv.le hA.le) hl _
    _ ≤ (parameterTolerance ψ K C q)^m := pow_le_pow_of_le_one ht.le ht1 hmD

theorem hit_mono {ι : Type*} (x : ι → ℝ) (q : ℕ) (ε η : ℝ)
    (h : ε ≤ η) (hh : hit x q ε) : hit x q η := by
  obtain ⟨p,hp⟩ := hh
  exact ⟨p,fun i => (hp i).trans_le h⟩

/-- The analytic theorem may now be applied in the parameter space. Its
hypotheses and pointwise transfer are all separate from the measure input. -/
theorem rational_parameter_reduction {m n : ℕ} (M : Fin n → Fin m → ℝ) (b : Fin n → ℝ)
    (K : ℕ) (hK : 0 < K) (T : Fin n → Fin m → ℤ) (β : Fin n → ℤ)
    (hM : ∀ j i, (K : ℝ) * M j i = T j i)
    (hb : ∀ j, (K : ℝ) * b j = β j)
    (ψ : ℕ → ℝ) (hψ : ∀ q, 0 < q → 0 < ψ q)
    (hmono : PositiveAntitone ψ) (hd : Diverges (fun q => (ψ q)^(m+n))) :
    let φ := parameterTolerance ψ K (chartCost K T)
    (∀ q, 0 < q → 0 < φ q) ∧ PositiveAntitone φ ∧
    Diverges (fun q => (φ q)^m) ∧
    (∀ u : Fin m → ℝ,
      (∀ N : ℕ, ∃ q : ℕ, N < q ∧ hit u q (φ q)) →
      ∀ N : ℕ, ∃ Q : ℕ, N < Q ∧ hit (graphPoint M b u) Q (ψ Q)) := by
  dsimp only
  have hc := chartCost_pos K T hK
  refine ⟨fun q hq => tolerance_pos ψ K _ hK hc hψ hq,
    tolerance_antitone ψ K _ hK hc hmono,
    tolerance_divergence ψ K m (m+n) _ hK hc (by omega) hψ hmono hd,?_⟩
  intro u hu
  apply rational_unbounded_transport M b K hK T β hM hb u ψ hψ
  intro N
  obtain ⟨q,hq,he⟩ := hu N
  refine ⟨q,hq,hit_mono u q _ _ ?_ he⟩
  exact min_le_right _ _


/-- The finite comparison is exactly nonsummability of the positive-indexed
real series used by the analytic statement. -/
theorem diverges_iff_not_summable (f : ℕ → ℝ) (hf : ∀ q, 0 < q → 0 ≤ f q) :
    Diverges f ↔ ¬ Summable (fun q : ℕ => f (q+1)) := by
  constructor
  · intro hd hs
    obtain ⟨N,hN⟩ := hd (∑' q : ℕ, f (q+1))
    have hle : partialSum f N ≤ ∑' q : ℕ, f (q+1) :=
      hs.sum_le_tsum (Finset.range N) (fun q _ => hf _ (by omega))
    exact (not_lt_of_ge hle) hN
  · intro hn B
    by_contra hB
    apply hn
    apply summable_of_sum_range_le (fun q => hf (q+1) (by omega)) (c := B)
    intro N
    by_contra hle
    exact hB ⟨N, lt_of_not_ge hle⟩

theorem tolerance_not_summable (ψ : ℕ → ℝ) (K m D : ℕ) (C : ℝ)
    (hK : 0 < K) (hC : 0 < C) (hmD : m ≤ D)
    (hψ : ∀ q, 0 < q → 0 < ψ q) (hm : PositiveAntitone ψ)
    (hd : ¬ Summable (fun q : ℕ => (ψ (q+1))^D)) :
    ¬ Summable (fun q : ℕ => (parameterTolerance ψ K C (q+1))^m) := by
  have h0 : Diverges (fun q => (ψ q)^D) :=
    (diverges_iff_not_summable _ (fun q hq => pow_nonneg (hψ q hq).le _)).mpr hd
  have h1 := tolerance_divergence ψ K m D C hK hC hmD hψ hm h0
  apply (diverges_iff_not_summable _ _).mp h1
  intro q hq
  exact pow_nonneg (tolerance_pos ψ K C hK hC hψ hq).le _

end
end SignalY.AffineApproximation

#print axioms SignalY.AffineApproximation.partial_mono_length
#print axioms SignalY.AffineApproximation.partial_mono_terms
#print axioms SignalY.AffineApproximation.diverges_of_dominates
#print axioms SignalY.AffineApproximation.partial_scale
#print axioms SignalY.AffineApproximation.divergence_scale
#print axioms SignalY.AffineApproximation.block_bound
#print axioms SignalY.AffineApproximation.divergence_multiples
#print axioms SignalY.AffineApproximation.tolerance_pos
#print axioms SignalY.AffineApproximation.tolerance_antitone
#print axioms SignalY.AffineApproximation.tolerance_lower_bound
#print axioms SignalY.AffineApproximation.tolerance_divergence
#print axioms SignalY.AffineApproximation.hit_mono
#print axioms SignalY.AffineApproximation.rational_parameter_reduction

#print axioms SignalY.AffineApproximation.diverges_iff_not_summable
#print axioms SignalY.AffineApproximation.tolerance_not_summable
