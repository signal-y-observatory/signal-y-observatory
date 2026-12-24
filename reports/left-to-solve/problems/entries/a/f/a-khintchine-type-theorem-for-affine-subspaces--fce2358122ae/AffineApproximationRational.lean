import AffineApproximationChart
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-! Rational affine denominator transport.
The integer matrix and offset are explicit witnesses for a common positive
denominator. No claim about irrational charts or full measure is made. -/
namespace SignalY.AffineApproximation
open Finset
open scoped BigOperators
noncomputable section

def liftNumerator {m n : ℕ} (K q : ℕ) (T : Fin n → Fin m → ℤ)
    (β : Fin n → ℤ) (a : Fin m → ℤ) : Fin m ⊕ Fin n → ℤ :=
  Sum.elim (fun i => (K : ℤ) * a i)
    (fun j => (∑ i, T j i * a i) + (q : ℤ) * β j)

theorem lift_front_exact {m n : ℕ} (M : Fin n → Fin m → ℝ) (b : Fin n → ℝ)
    (K q : ℕ) (T : Fin n → Fin m → ℤ) (β : Fin n → ℤ)
    (u : Fin m → ℝ) (a : Fin m → ℤ) (i : Fin m) :
    ((K*q : ℕ) : ℝ) * graphPoint M b u (Sum.inl i) -
      (liftNumerator K q T β a (Sum.inl i) : ℝ) =
      (K : ℝ) * residual q u a i := by
  change ((K*q : ℕ) : ℝ) * u i - (((K : ℤ) * a i : ℤ) : ℝ) = _
  unfold residual
  push_cast
  ring

theorem scaled_linear {m n : ℕ} (M : Fin n → Fin m → ℝ) (K : ℕ)
    (T : Fin n → Fin m → ℤ) (hM : ∀ j i, (K : ℝ) * M j i = T j i)
    (u : Fin m → ℝ) (j : Fin n) :
    linear (fun j i => (T j i : ℝ)) u j = (K : ℝ) * linear M u j := by
  unfold linear
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (T j i : ℝ) * u i = (K : ℝ) * (M j i * u i)
  rw [← hM j i]
  ring

/-- The numerator address is retained in the original ambient lattice.
The integer offset cancels exactly, not merely modulo a tolerance. -/
theorem lift_row_exact {m n : ℕ} (M : Fin n → Fin m → ℝ) (b : Fin n → ℝ)
    (K q : ℕ) (T : Fin n → Fin m → ℤ) (β : Fin n → ℤ)
    (hM : ∀ j i, (K : ℝ) * M j i = T j i)
    (hb : ∀ j, (K : ℝ) * b j = β j)
    (u : Fin m → ℝ) (a : Fin m → ℤ) (j : Fin n) :
    ((K*q : ℕ) : ℝ) * graphPoint M b u (Sum.inr j) -
      (liftNumerator K q T β a (Sum.inr j) : ℝ) =
      linear (fun j i => (T j i : ℝ)) (residual q u a) j := by
  change ((K*q : ℕ) : ℝ) * (linear M u j + b j) -
    (((∑ i, T j i * a i) + (q : ℤ) * β j : ℤ) : ℝ) = _
  push_cast
  unfold residual
  rw [linear_sub, linear_scale]
  change (K : ℝ) * (q : ℝ) * (linear M u j + b j) -
    (linear (fun j i => (T j i : ℝ)) (fun i => (a i : ℝ)) j +
      (q : ℝ) * (β j : ℝ)) = _
  rw [scaled_linear M K T hM u j, ← hb j]
  ring

theorem lift_numerator_recovers {m n : ℕ} (K q : ℕ) (hK : 0 < K)
    (T : Fin n → Fin m → ℤ) (β : Fin n → ℤ) (a a' : Fin m → ℤ) :
    liftNumerator K q T β a = liftNumerator K q T β a' ↔ a = a' := by
  constructor
  · intro h
    funext i
    have hi := congrFun h (Sum.inl i)
    change (K : ℤ) * a i = (K : ℤ) * a' i at hi
    have hk : (K : ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hK)
    exact mul_left_cancel₀ hk hi
  · rintro rfl
    rfl

theorem positive_scaled_denominator (K q : ℕ) (hK : 0 < K) (hq : 0 < q) :
    0 < K*q := Nat.mul_pos hK hq

theorem scaled_denominator_injective (K : ℕ) (hK : 0 < K) :
    Function.Injective (fun q : ℕ => K*q) := by
  intro q q' h
  exact Nat.eq_of_mul_eq_mul_left hK h

/-- A single error budget for both blocks with the same denominator.
No approximation is accepted independently of the original witness. -/
theorem rational_hit_of_budget {m n : ℕ} (M : Fin n → Fin m → ℝ) (b : Fin n → ℝ)
    (K q : ℕ) (T : Fin n → Fin m → ℤ) (β : Fin n → ℤ)
    (hM : ∀ j i, (K : ℝ) * M j i = T j i)
    (hb : ∀ j, (K : ℝ) * b j = β j)
    (u : Fin m → ℝ) (a : Fin m → ℤ) (δ ε : ℝ)
    (he : ∀ i, |residual q u a i| ≤ δ)
    (hf : (K : ℝ)*δ < ε)
    (hr : ∀ j, (∑ i, |(T j i : ℝ)|)*δ < ε) :
    hit (graphPoint M b u) (K*q) ε := by
  refine ⟨liftNumerator K q T β a, ?_⟩
  rintro (i|j)
  · rw [lift_front_exact, abs_mul, abs_of_nonneg (Nat.cast_nonneg K)]
    exact (mul_le_mul_of_nonneg_left (he i) (Nat.cast_nonneg K)).trans_lt hf
  · rw [lift_row_exact M b K q T β hM hb u a j]
    exact (linear_error_bound (fun j i => (T j i : ℝ)) (residual q u a) δ he j).trans_lt (hr j)

/-- One finite chart constant simultaneously dominates both blocks. -/
def chartCost {m n : ℕ} (K : ℕ) (T : Fin n → Fin m → ℤ) : ℝ :=
  (K : ℝ) + ∑ j, ∑ i, |(T j i : ℝ)|

theorem chartCost_front {m n : ℕ} (K : ℕ) (T : Fin n → Fin m → ℤ) :
    (K : ℝ) ≤ chartCost K T := by
  unfold chartCost
  have hs : 0 ≤ ∑ j, ∑ i, |(T j i : ℝ)| :=
    Finset.sum_nonneg (fun j _ => Finset.sum_nonneg (fun i _ => abs_nonneg _))
  linarith

theorem chartCost_row {m n : ℕ} (K : ℕ) (T : Fin n → Fin m → ℤ) (j : Fin n) :
    (∑ i, |(T j i : ℝ)|) ≤ chartCost K T := by
  have hs : (∑ i, |(T j i : ℝ)|) ≤ ∑ k, ∑ i, |(T k i : ℝ)| :=
    Finset.single_le_sum (f := fun k : Fin n => ∑ i, |(T k i : ℝ)|)
      (fun k _ => Finset.sum_nonneg (fun i _ => abs_nonneg _)) (Finset.mem_univ j)
  have hk : 0 ≤ (K : ℝ) := Nat.cast_nonneg K
  unfold chartCost
  linarith

theorem chartCost_pos {m n : ℕ} (K : ℕ) (T : Fin n → Fin m → ℤ) (hK : 0 < K) :
    0 < chartCost K T :=
  (Nat.cast_pos.mpr hK : (0 : ℝ) < K).trans_le (chartCost_front K T)

theorem scaled_budget_lt (C ε v : ℝ) (hC : 0 < C) (hε : 0 < ε) (hv : v ≤ C) :
    v * (ε / (C+1)) < ε := by
  have hc : 0 < C+1 := by linarith
  rw [← mul_div_assoc, div_lt_iff₀ hc]
  calc
    v * ε ≤ C * ε := mul_le_mul_of_nonneg_right hv hε.le
    _ < ε * (C+1) := by nlinarith

/-- Every hit in the smaller parameter chart lifts into the original ambient
chart with the same positive tolerance function evaluated at the lifted denominator. -/
theorem rational_hit_transport {m n : ℕ} (M : Fin n → Fin m → ℝ) (b : Fin n → ℝ)
    (K q : ℕ) (hK : 0 < K) (T : Fin n → Fin m → ℤ) (β : Fin n → ℤ)
    (hM : ∀ j i, (K : ℝ) * M j i = T j i)
    (hb : ∀ j, (K : ℝ) * b j = β j)
    (u : Fin m → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hu : hit u q (ε / (chartCost K T + 1))) :
    hit (graphPoint M b u) (K*q) ε := by
  obtain ⟨a,ha⟩ := hu
  apply rational_hit_of_budget M b K q T β hM hb u a (ε / (chartCost K T + 1)) ε
  · exact fun i => (ha i).le
  · exact scaled_budget_lt _ _ _ (chartCost_pos K T hK) hε (chartCost_front K T)
  · intro j
    exact scaled_budget_lt _ _ _ (chartCost_pos K T hK) hε (chartCost_row K T j)

/-- Unbounded parameter hits retain unbounded positive ambient denominators.
This is pointwise, not a metric or almost-everywhere theorem. -/
theorem rational_unbounded_transport {m n : ℕ} (M : Fin n → Fin m → ℝ) (b : Fin n → ℝ)
    (K : ℕ) (hK : 0 < K) (T : Fin n → Fin m → ℤ) (β : Fin n → ℤ)
    (hM : ∀ j i, (K : ℝ) * M j i = T j i)
    (hb : ∀ j, (K : ℝ) * b j = β j)
    (u : Fin m → ℝ) (ψ : ℕ → ℝ) (hψ : ∀ q, 0 < q → 0 < ψ q)
    (hu : ∀ N : ℕ, ∃ q : ℕ, N < q ∧ hit u q (ψ (K*q) / (chartCost K T + 1))) :
    ∀ N : ℕ, ∃ Q : ℕ, N < Q ∧ hit (graphPoint M b u) Q (ψ Q) := by
  intro N
  obtain ⟨q,hq,he⟩ := hu N
  refine ⟨K*q, ?_, rational_hit_transport M b K q hK T β hM hb u _ (hψ (K*q) (Nat.mul_pos hK (by omega))) he⟩
  have hk : 1 ≤ K := by omega
  have hle : q ≤ K*q := by
    simpa using Nat.mul_le_mul_right q hk
  exact hq.trans_le hle



/-- Finitely many rational readings admit one positive common denominator.
The hypothesis states rationality by an explicit integer numerator witness. -/
theorem common_denominator {ι : Type*} (x : ι → ℝ) (s : Finset ι)
    (hx : ∀ i, ∃ k : ℕ, 0 < k ∧ ∃ a : ℤ, (k : ℝ) * x i = a) :
    ∃ K : ℕ, 0 < K ∧ ∀ i ∈ s, ∃ a : ℤ, (K : ℝ) * x i = a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      exact ⟨1, by decide, by simp⟩
  | @insert i s hi ih =>
      obtain ⟨K,hK,hKs⟩ := ih
      obtain ⟨k,hk,a,ha⟩ := hx i
      refine ⟨K*k,Nat.mul_pos hK hk,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hjs
      · refine ⟨(K : ℤ)*a,?_⟩
        push_cast
        calc
          (K : ℝ) * (k : ℝ) * x j = (K : ℝ) * ((k : ℝ) * x j) := by ring
          _ = (K : ℝ) * (a : ℝ) := by rw [ha]
      · obtain ⟨c,hc⟩ := hKs j hjs
        refine ⟨(k : ℤ)*c,?_⟩
        push_cast
        calc
          (K : ℝ) * (k : ℝ) * x j = (k : ℝ) * ((K : ℝ) * x j) := by ring
          _ = (k : ℝ) * (c : ℝ) := by rw [hc]

/-- Clear matrix and offset denominators together, not separately. -/
theorem rational_chart_witness {m n : ℕ} (M : Fin n → Fin m → ℝ) (b : Fin n → ℝ)
    (hM : ∀ j i, ∃ k : ℕ, 0 < k ∧ ∃ a : ℤ, (k : ℝ) * M j i = a)
    (hb : ∀ j, ∃ k : ℕ, 0 < k ∧ ∃ a : ℤ, (k : ℝ) * b j = a) :
    ∃ (K : ℕ) (T : Fin n → Fin m → ℤ) (β : Fin n → ℤ),
      0 < K ∧ (∀ j i, (K : ℝ) * M j i = T j i) ∧
        (∀ j, (K : ℝ) * b j = β j) := by
  classical
  let x : (Fin n × Fin m) ⊕ Fin n → ℝ := Sum.elim (fun p => M p.1 p.2) b
  have hx : ∀ z, ∃ k : ℕ, 0 < k ∧ ∃ a : ℤ, (k : ℝ) * x z = a := by
    rintro (p|j)
    · exact hM p.1 p.2
    · exact hb j
  obtain ⟨K,hK,h⟩ := common_denominator x Finset.univ hx
  have h' : ∀ z, ∃ a : ℤ, (K : ℝ) * x z = a :=
    fun z => h z (Finset.mem_univ z)
  let nums : (Fin n × Fin m) ⊕ Fin n → ℤ := fun z => Classical.choose (h' z)
  refine ⟨K,fun j i => nums (Sum.inl (j,i)),fun j => nums (Sum.inr j),hK,?_,?_⟩
  · intro j i
    exact Classical.choose_spec (h' (Sum.inl (j,i)))
  · intro j
    exact Classical.choose_spec (h' (Sum.inr j))

/-- A worked rational line: y=u/2+1/3, q=5, K=6, u=201/500.
The numerator pair (12,16) comes from the original parameter numerator 2. -/
theorem rational_line_numerators :
    liftNumerator 6 5 (fun _ _ : Fin 1 => (3 : ℤ)) (fun _ => 2) (fun _ => 2)
        (Sum.inl 0) = 12 ∧
    liftNumerator 6 5 (fun _ _ : Fin 1 => (3 : ℤ)) (fun _ => 2) (fun _ => 2)
        (Sum.inr 0) = 16 := by
  norm_num [liftNumerator]

theorem rational_line_errors :
    (30 : ℝ) * graphPoint (fun _ _ : Fin 1 => (1/2 : ℝ)) (fun _ => 1/3)
      (fun _ => 201/500) (Sum.inl 0) - 12 = 3/50 ∧
    (30 : ℝ) * graphPoint (fun _ _ : Fin 1 => (1/2 : ℝ)) (fun _ => 1/3)
      (fun _ => 201/500) (Sum.inr 0) - 16 = 3/100 := by
  norm_num [graphPoint, linear]

end
end SignalY.AffineApproximation

#print axioms SignalY.AffineApproximation.lift_front_exact
#print axioms SignalY.AffineApproximation.scaled_linear
#print axioms SignalY.AffineApproximation.lift_row_exact
#print axioms SignalY.AffineApproximation.lift_numerator_recovers
#print axioms SignalY.AffineApproximation.positive_scaled_denominator
#print axioms SignalY.AffineApproximation.scaled_denominator_injective
#print axioms SignalY.AffineApproximation.rational_hit_of_budget
#print axioms SignalY.AffineApproximation.chartCost_front
#print axioms SignalY.AffineApproximation.chartCost_row
#print axioms SignalY.AffineApproximation.chartCost_pos
#print axioms SignalY.AffineApproximation.scaled_budget_lt
#print axioms SignalY.AffineApproximation.rational_hit_transport
#print axioms SignalY.AffineApproximation.rational_unbounded_transport

#print axioms SignalY.AffineApproximation.rational_line_numerators
#print axioms SignalY.AffineApproximation.rational_line_errors

#print axioms SignalY.AffineApproximation.common_denominator
#print axioms SignalY.AffineApproximation.rational_chart_witness
