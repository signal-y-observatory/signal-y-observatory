import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.NormNum
import Mathlib.Logic.Equiv.Fin.Basic

/-! An exact affine chart for simultaneous rational approximation.
Metric and denominator conditions remain explicit. This is not a proof
of the measure-theoretic divergence conjecture. -/
namespace SignalY.AffineApproximation
open Finset
open scoped BigOperators
noncomputable section

def linear {m n : ℕ} (M : Fin n → Fin m → ℝ) (u : Fin m → ℝ) (j : Fin n) : ℝ :=
  ∑ i, M j i * u i

def graphPoint {m n : ℕ} (M : Fin n → Fin m → ℝ) (b : Fin n → ℝ)
    (u : Fin m → ℝ) : Fin m ⊕ Fin n → ℝ :=
  Sum.elim u (fun j => linear M u j + b j)

def hit {ι : Type*} (x : ι → ℝ) (q : ℕ) (ε : ℝ) : Prop :=
  ∃ p : ι → ℤ, ∀ i, |(q : ℝ) * x i - (p i : ℝ)| < ε

def residual {m : ℕ} (q : ℕ) (u : Fin m → ℝ) (a : Fin m → ℤ) : Fin m → ℝ :=
  fun i => (q : ℝ) * u i - (a i : ℝ)

def rowResidue {m n : ℕ} (M : Fin n → Fin m → ℝ) (b : Fin n → ℝ)
    (q : ℕ) (a : Fin m → ℤ) (c : Fin n → ℤ) (j : Fin n) : ℝ :=
  linear M (fun i => (a i : ℝ)) j + (q : ℝ) * b j - (c j : ℝ)

theorem linear_sub {m n : ℕ} (M : Fin n → Fin m → ℝ) (u v : Fin m → ℝ) (j : Fin n) :
    linear M (fun i => u i - v i) j = linear M u j - linear M v j := by
  simp [linear, mul_sub, Finset.sum_sub_distrib]

theorem linear_scale {m n : ℕ} (M : Fin n → Fin m → ℝ) (u : Fin m → ℝ)
    (k : ℝ) (j : Fin n) :
    linear M (fun i => k * u i) j = k * linear M u j := by
  simp only [linear, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The continuous displacement and the integer numerator mismatch
combine to give the actual ambient residual. -/
theorem exact_row_residual {m n : ℕ} (M : Fin n → Fin m → ℝ) (b : Fin n → ℝ)
    (q : ℕ) (u : Fin m → ℝ) (a : Fin m → ℤ) (c : Fin n → ℤ) (j : Fin n) :
    (q : ℝ) * graphPoint M b u (Sum.inr j) - (c j : ℝ) =
      linear M (residual q u a) j + rowResidue M b q a c j := by
  unfold residual rowResidue
  rw [linear_sub,linear_scale]
  change (q : ℝ) * (linear M u j + b j) - (c j : ℝ) = _
  ring

/-- Recover the pair of original integer numerator vectors in both directions.
Neither a near parameter point nor an independent near row is sufficient. -/
theorem graph_hit_iff {m n : ℕ} (M : Fin n → Fin m → ℝ) (b : Fin n → ℝ)
    (q : ℕ) (u : Fin m → ℝ) (ε : ℝ) :
    hit (graphPoint M b u) q ε ↔
    ∃ (a : Fin m → ℤ) (c : Fin n → ℤ),
      (∀ i, |residual q u a i| < ε) ∧
      (∀ j, |linear M (residual q u a) j + rowResidue M b q a c j| < ε) := by
  constructor
  · rintro ⟨p,hp⟩
    refine ⟨fun i => p (Sum.inl i),fun j => p (Sum.inr j),?_,?_⟩
    · intro i
      exact hp (Sum.inl i)
    · intro j
      rw [← exact_row_residual]
      exact hp (Sum.inr j)
  · rintro ⟨a,c,ha,hc⟩
    refine ⟨Sum.elim a c,?_⟩
    rintro (i | j)
    · exact ha i
    · change |(q : ℝ) * graphPoint M b u (Sum.inr j) - (c j : ℝ)| < ε
      rw [exact_row_residual M b q u a c j]
      exact hc j

/-- The row-sum bound pays for genuine metric distortion. -/
theorem linear_error_bound {m n : ℕ} (M : Fin n → Fin m → ℝ)
    (e : Fin m → ℝ) (δ : ℝ) (h : ∀ i, |e i| ≤ δ) (j : Fin n) :
    |linear M e j| ≤ (∑ i, |M j i|) * δ := by
  calc
    |linear M e j| ≤ ∑ i, |M j i * e i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, |M j i| * |e i| := by simp [abs_mul]
    _ ≤ ∑ i, |M j i| * δ := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)
    _ = (∑ i, |M j i|) * δ := by rw [Finset.sum_mul]

/-- Sufficient split budget: parameter error and row residue must fit the
same original ambient error, rather than separate denominators. -/
theorem graph_hit_of_split_budget {m n : ℕ} (M : Fin n → Fin m → ℝ) (b : Fin n → ℝ)
    (q : ℕ) (u : Fin m → ℝ) (a : Fin m → ℤ) (c : Fin n → ℤ) (ε δ : ℝ)
    (hδε : δ < ε) (he : ∀ i, |residual q u a i| ≤ δ)
    (hr : ∀ j, (∑ i, |M j i|) * δ + |rowResidue M b q a c j| < ε) :
    hit (graphPoint M b u) q ε := by
  apply (graph_hit_iff M b q u ε).mpr
  refine ⟨a,c,fun i => (he i).trans_lt hδε,?_⟩
  intro j
  have hb := linear_error_bound M (residual q u a) δ he j
  calc
    |linear M (residual q u a) j + rowResidue M b q a c j| ≤
        |linear M (residual q u a) j| + |rowResidue M b q a c j| := abs_add_le _ _
    _ ≤ (∑ i, |M j i|) * δ + |rowResidue M b q a c j| := by linarith
    _ < ε := hr j

/-- Relabeling coordinates preserves numerator witnesses exactly. -/
theorem hit_reindex {ι κ : Type*} (e : ι ≃ κ) (x : ι → ℝ) (q : ℕ) (ε : ℝ) :
    hit (fun j => x (e.symm j)) q ε ↔ hit x q ε := by
  constructor
  · rintro ⟨p,hp⟩
    refine ⟨fun i => p (e i),?_⟩
    intro i
    simpa using hp (e i)
  · rintro ⟨p,hp⟩
    exact ⟨fun j => p (e.symm j),fun j => hp (e.symm j)⟩

theorem graph_fin_hit_iff {m n : ℕ} (M : Fin n → Fin m → ℝ) (b : Fin n → ℝ)
    (q : ℕ) (u : Fin m → ℝ) (ε : ℝ) :
    hit (fun k : Fin (m+n) => graphPoint M b u (finSumFinEquiv.symm k)) q ε ↔
    ∃ (a : Fin m → ℤ) (c : Fin n → ℤ),
      (∀ i, |residual q u a i| < ε) ∧
      (∀ j, |linear M (residual q u a) j + rowResidue M b q a c j| < ε) :=
  (hit_reindex finSumFinEquiv (graphPoint M b u) q ε).trans (graph_hit_iff M b q u ε)

/-- Original parameter coordinates are exactly recovered from the graph. -/
theorem graph_recovers {m n : ℕ} (M : Fin n → Fin m → ℝ) (b : Fin n → ℝ)
    (u v : Fin m → ℝ) :
    graphPoint M b u = graphPoint M b v ↔ u = v := by
  constructor
  · intro h
    funext i
    exact congrFun h (Sum.inl i)
  · rintro rfl
    rfl

/-- Integer translations preserve the exact denominator, radius and
set of admitted hit positions by a reversible change of numerator. -/
theorem integer_translate_hit_iff {ι : Type*} (x : ι → ℝ) (z : ι → ℤ)
    (q : ℕ) (ε : ℝ) :
    hit (fun i => x i + (z i : ℝ)) q ε ↔ hit x q ε := by
  constructor
  · rintro ⟨p,hp⟩
    refine ⟨fun i => p i - (q : ℤ) * z i,?_⟩
    intro i
    push_cast
    have he : (q : ℝ)*x i - ((p i : ℝ)-(q : ℝ)*(z i : ℝ)) =
      (q : ℝ)*(x i+(z i : ℝ))-(p i : ℝ) := by ring
    rw [he]
    exact hp i
  · rintro ⟨p,hp⟩
    refine ⟨fun i => p i + (q : ℤ) * z i,?_⟩
    intro i
    push_cast
    have he : (q : ℝ)*(x i+(z i : ℝ))-((p i : ℝ)+(q : ℝ)*(z i : ℝ)) =
      (q : ℝ)*x i-(p i : ℝ) := by ring
    rw [he]
    exact hp i

theorem integer_translate_all_denominators {ι : Type*} (x : ι → ℝ) (z : ι → ℤ)
    (ψ : ℕ → ℝ) :
    {q : ℕ | 0 < q ∧ hit (fun i => x i + (z i : ℝ)) q (ψ q)} =
    {q : ℕ | 0 < q ∧ hit x q (ψ q)} := by
  ext q
  simp only [Set.mem_ofPred_eq,integer_translate_hit_iff]

/-- A nonintegral shift cannot be treated as a harmless change of the
original integer numerator lattice at fixed denominator. -/
theorem zero_hit_quarter : hit (fun _ : Unit => (0 : ℝ)) 1 (1/4) := by
  refine ⟨fun _ => 0,?_⟩
  intro i
  norm_num

theorem half_not_hit_quarter : ¬ hit (fun _ : Unit => (1/2 : ℝ)) 1 (1/4) := by
  rintro ⟨p,hp⟩
  have h := hp ()
  norm_num at h
  obtain ⟨hl,hu⟩ := abs_lt.mp h
  have hp0 : 0 < (p () : ℝ) := by linarith
  have hz : 0 < p () := by exact_mod_cast hp0
  have hz1 : 1 ≤ p () := by omega
  have hr : (1 : ℝ) ≤ (p () : ℝ) := by exact_mod_cast hz1
  linarith

end
end SignalY.AffineApproximation

#print axioms SignalY.AffineApproximation.linear_sub
#print axioms SignalY.AffineApproximation.linear_scale
#print axioms SignalY.AffineApproximation.exact_row_residual
#print axioms SignalY.AffineApproximation.graph_hit_iff
#print axioms SignalY.AffineApproximation.graph_recovers
#print axioms SignalY.AffineApproximation.integer_translate_hit_iff
#print axioms SignalY.AffineApproximation.integer_translate_all_denominators

#print axioms SignalY.AffineApproximation.linear_error_bound
#print axioms SignalY.AffineApproximation.graph_hit_of_split_budget
#print axioms SignalY.AffineApproximation.hit_reindex
#print axioms SignalY.AffineApproximation.graph_fin_hit_iff
#print axioms SignalY.AffineApproximation.zero_hit_quarter
#print axioms SignalY.AffineApproximation.half_not_hit_quarter
