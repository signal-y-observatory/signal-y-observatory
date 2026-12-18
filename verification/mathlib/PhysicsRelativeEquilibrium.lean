import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! PDF §8.7, p. 343 (printed p. 267): the fixed relative solution and its
initial-value uniqueness obligation. The force field is supplied. -/
namespace SignalY.PhysicsRelativeEquilibrium

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def SolvesRelative (s : Set ℝ) (μ : ℝ) (force : E → E) (r v a : ℝ → E) : Prop :=
  ∀ t ∈ s, HasDerivWithinAt r (v t) s t ∧ HasDerivWithinAt v (a t) s t ∧
    μ • a t = -force (r t)

def UniqueRelativeFrom (s : Set ℝ) (μ : ℝ) (force : E → E) (t₀ : ℝ) : Prop :=
  ∀ r v a R V A, SolvesRelative s μ force r v a → SolvesRelative s μ force R V A →
    r t₀ = R t₀ → v t₀ = V t₀ → s.EqOn r R

theorem fixed_requires_zero_velocity_and_force {s : Set ℝ} {μ : ℝ} {force : E → E}
    {r v a : ℝ → E} {r₀ : E} {t₀ : ℝ} (ht₀ : t₀ ∈ s) (unique : UniqueDiffOn ℝ s)
    (solves : SolvesRelative s μ force r v a) (fixed : ∀ t ∈ s, r t = r₀) :
    (∀ t ∈ s, v t = 0) ∧ force r₀ = 0 := by
  have hv : ∀ t ∈ s, v t = 0 := by
    intro t ht
    have zero : HasDerivWithinAt r 0 s t :=
      (hasDerivWithinAt_const t s r₀).congr fixed (fixed t ht)
    exact ((solves t ht).1.derivWithin (unique t ht)).symm.trans
      (zero.derivWithin (unique t ht))
  have zero : HasDerivWithinAt v 0 s t₀ :=
    (hasDerivWithinAt_const t₀ s (0 : E)).congr hv (hv t₀ ht₀)
  have ha : a t₀ = 0 := ((solves t₀ ht₀).2.1.derivWithin (unique t₀ ht₀)).symm.trans
    (zero.derivWithin (unique t₀ ht₀))
  have eq := (solves t₀ ht₀).2.2
  rw [ha, smul_zero, fixed t₀ ht₀] at eq
  exact ⟨hv, neg_eq_zero.mp eq.symm⟩

theorem rest_solution {s : Set ℝ} {μ : ℝ} {force : E → E} {r₀ : E}
    (zeroForce : force r₀ = 0) :
    SolvesRelative s μ force (fun _ => r₀) (fun _ => 0) (fun _ => 0) := by
  intro t _
  exact ⟨hasDerivWithinAt_const t s r₀, hasDerivWithinAt_const t s (0 : E), by simp [zeroForce]⟩

theorem zero_initial_stays_fixed_under_uniqueness {s : Set ℝ} {μ : ℝ} {force : E → E}
    {r v a : ℝ → E} {r₀ : E} {t₀ : ℝ}
    (solves : SolvesRelative s μ force r v a) (unique : UniqueRelativeFrom s μ force t₀)
    (hPos : r t₀ = r₀) (hVel : v t₀ = 0) (hForce : force r₀ = 0) :
    ∀ t ∈ s, r t = r₀ :=
  unique r v a (fun _ => r₀) (fun _ => 0) (fun _ => 0)
    solves (rest_solution hForce) hPos hVel

noncomputable def squareRootForce (x : ℝ) : ℝ := -12 * Real.sqrt x

/-- The same zero initial state can also follow r(t)=t^4 if the force law
does not provide uniqueness. This trajectory is defined on all real times. -/
theorem fourth_power_solution :
    SolvesRelative Set.univ 1 squareRootForce (fun t => t ^ 4)
      (fun t => 4 * t ^ 3) (fun t => 12 * t ^ 2) := by
  intro t _
  have hr : HasDerivAt (fun u : ℝ => u ^ 4) (4 * t ^ 3) t := by
    simpa using hasDerivAt_pow 4 t
  have hv : HasDerivAt (fun u : ℝ => 4 * u ^ 3) (12 * t ^ 2) t := by
    have h : HasDerivAt (fun u : ℝ => 4 * u ^ 3) (4 * (3 * t ^ (3-1 : ℕ))) t :=
      (hasDerivAt_pow 3 t).const_mul (4 : ℝ)
    have coeff : 4 * (3 * t ^ (3-1 : ℕ)) = 12 * t ^ 2 := by ring
    rwa [coeff] at h
  refine ⟨hr.hasDerivWithinAt, hv.hasDerivWithinAt, ?_⟩
  rw [one_smul]
  change 12 * t ^ 2 = -squareRootForce (t ^ 4)
  rw [squareRootForce, show t ^ 4 = (t ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg t)]
  ring

theorem zero_initial_does_not_imply_uniqueness :
    ¬ UniqueRelativeFrom Set.univ 1 squareRootForce 0 := by
  intro unique
  have zero : squareRootForce (0 : ℝ) = 0 := by norm_num [squareRootForce]
  have same := unique (fun t => t ^ 4) (fun t => 4 * t ^ 3) (fun t => 12 * t ^ 2)
    (fun _ => 0) (fun _ => 0) (fun _ => 0) fourth_power_solution (rest_solution zero)
    (by norm_num) (by norm_num)
  have wrong := same (Set.mem_univ (1 : ℝ))
  norm_num at wrong

/-- From the §8.6 unit-mass trajectory: relative velocity -2t, reduced mass 1/2,
and potential V(r)=r. Energy is constant although relative position is not. -/
theorem conserved_energy_with_moving_relation :
    ∃ r v : ℝ → ℝ, SolvesRelative Set.univ (1 / 2) (fun _ => 1) r v (fun _ => -2) ∧
      (∀ t, (1 / 4) * (v t) ^ 2 + r t = 2) ∧ r 0 = 2 ∧ r 1 = 1 := by
  refine ⟨fun t => 2 - t ^ 2, fun t => -2 * t, ?_, ?_, by norm_num, by norm_num⟩
  · intro t _
    have hSq : HasDerivAt (fun u : ℝ => u ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    have hR : HasDerivAt (fun u : ℝ => 2 - u ^ 2) ((0 : ℝ) - 2 * t) t :=
      (hasDerivAt_const t (2 : ℝ)).sub hSq
    rw [zero_sub, ← neg_mul] at hR
    have hV : HasDerivAt (fun u : ℝ => -2 * u) ((-2 : ℝ) * 1) t :=
      (hasDerivAt_id t).const_mul (-2)
    rw [mul_one] at hV
    exact ⟨hR.hasDerivWithinAt, hV.hasDerivWithinAt, by norm_num [smul_eq_mul]⟩
  · intro t
    ring

end SignalY.PhysicsRelativeEquilibrium

#print axioms SignalY.PhysicsRelativeEquilibrium.fixed_requires_zero_velocity_and_force
#print axioms SignalY.PhysicsRelativeEquilibrium.rest_solution
#print axioms SignalY.PhysicsRelativeEquilibrium.zero_initial_stays_fixed_under_uniqueness
#print axioms SignalY.PhysicsRelativeEquilibrium.fourth_power_solution
#print axioms SignalY.PhysicsRelativeEquilibrium.zero_initial_does_not_imply_uniqueness
#print axioms SignalY.PhysicsRelativeEquilibrium.conserved_energy_with_moving_relation
