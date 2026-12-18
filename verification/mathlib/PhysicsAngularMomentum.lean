import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! PDF §8.8, p. 343 (printed p. 267). A central force is supplied.
The cross product is the standard oriented product on three coordinates. -/
namespace SignalY.PhysicsAngularMomentum

open scoped Matrix

abbrev Vec := Fin 3 → ℝ

noncomputable def angular (μ : ℝ) (r v : Vec) : Vec := μ • (r ⨯₃ v)

theorem cross_derivative {r v : ℝ → Vec} {rdot vdot : Vec} {s : Set ℝ} {t : ℝ}
    (hr : HasDerivWithinAt r rdot s t) (hv : HasDerivWithinAt v vdot s t) :
    HasDerivWithinAt (fun u => r u ⨯₃ v u) (rdot ⨯₃ v t + r t ⨯₃ vdot) s t := by
  have a := hasDerivWithinAt_pi.mp hr
  have b := hasDerivWithinAt_pi.mp hv
  have h (i j : Fin 3) :
      HasDerivWithinAt (fun u => r u i * v u j - r u j * v u i)
        ((rdot i * v t j - rdot j * v t i) + (r t i * vdot j - r t j * vdot i)) s t := by
    have d : HasDerivWithinAt (fun u => r u i * v u j - r u j * v u i)
        ((rdot i * v t j + r t i * vdot j) - (rdot j * v t i + r t j * vdot i)) s t :=
      ((a i).mul (b j)).sub ((a j).mul (b i))
    rwa [show (rdot i * v t j + r t i * vdot j) - (rdot j * v t i + r t j * vdot i) =
      (rdot i * v t j - rdot j * v t i) + (r t i * vdot j - r t j * vdot i) by ring] at d
  apply hasDerivWithinAt_pi.mpr
  intro i
  fin_cases i
  · simpa [cross_apply] using h 1 2
  · simpa [cross_apply] using h 2 0
  · simpa [cross_apply] using h 0 1

theorem opposite_force_torque (A B g : Vec) :
    A ⨯₃ g + B ⨯₃ (-g) = -((B - A) ⨯₃ g) := by
  funext i
  fin_cases i <;> simp [cross_apply] <;> ring

theorem relative_angular_rate {r v : ℝ → Vec} {a g : Vec} {μ : ℝ} {s : Set ℝ} {t : ℝ}
    (hr : HasDerivWithinAt r (v t) s t) (hv : HasDerivWithinAt v a s t)
    (force : μ • a = -g) :
    HasDerivWithinAt (fun u => angular μ (r u) (v u)) (-(r t ⨯₃ g)) s t := by
  have h : HasDerivWithinAt (fun u => angular μ (r u) (v u))
      (μ • (v t ⨯₃ v t + r t ⨯₃ a)) s t := (cross_derivative hr hv).const_smul μ
  rw [cross_self, zero_add, ← (crossProduct (r t)).map_smul μ a, force, map_neg] at h
  exact h

theorem central_zero_torque (r : Vec) (k : ℝ) : r ⨯₃ (k • r) = 0 := by
  rw [map_smul, cross_self, smul_zero]

theorem central_angular_constant {r v a g : ℝ → Vec} {μ : ℝ} {s : Set ℝ}
    (interval : Convex ℝ s) (unique : UniqueDiffOn ℝ s)
    (hr : ∀ t ∈ s, HasDerivWithinAt r (v t) s t)
    (hv : ∀ t ∈ s, HasDerivWithinAt v (a t) s t)
    (force : ∀ t ∈ s, μ • a t = -g t)
    (central : ∀ t ∈ s, ∃ k : ℝ, g t = k • r t)
    {t u : ℝ} (ht : t ∈ s) (hu : u ∈ s) :
    angular μ (r t) (v t) = angular μ (r u) (v u) := by
  have h (x : ℝ) (hx : x ∈ s) :
      HasDerivWithinAt (fun y => angular μ (r y) (v y)) 0 s x := by
    obtain ⟨k, hk⟩ := central x hx
    have d := relative_angular_rate (hr x hx) (hv x hx) (force x hx)
    rwa [hk, central_zero_torque, neg_zero] at d
  refine interval.is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
    (fun x hx => (h x hx).differentiableWithinAt) ?_ ht hu
  intro x hx
  have hF : HasFDerivWithinAt (fun y => angular μ (r y) (v y))
      (ContinuousLinearMap.toSpanSingleton ℝ (0 : Vec)) s x := (h x hx).hasFDerivWithinAt
  rw [hF.fderivWithin (unique x hx)]
  ext
  simp

theorem perpendicular_to_angular (r v : Vec) (μ : ℝ) :
    r ⬝ᵥ angular μ r v = 0 ∧ v ⬝ᵥ angular μ r v = 0 := by
  simp [angular, dotProduct_smul]

/-- Net force cancels, but for perpendicular displacement and force the
torque is the nonzero third-coordinate vector. -/
theorem opposite_noncentral_forces_have_nonzero_torque :
    ∃ A B g : Vec, g + (-g) = 0 ∧ A ⨯₃ g + B ⨯₃ (-g) = ![0, 0, -1] ∧
      A ⨯₃ g + B ⨯₃ (-g) ≠ 0 := by
  let A : Vec := 0
  let B : Vec := ![1, 0, 0]
  let g : Vec := ![0, 1, 0]
  have h : A ⨯₃ g + B ⨯₃ (-g) = ![0, 0, -1] := by
    funext i
    fin_cases i <;> norm_num [A, B, g, cross_apply]
  refine ⟨A, B, g, add_neg_cancel g, h, ?_⟩
  rw [h]
  intro z
  have third := congrFun z (2 : Fin 3)
  norm_num at third

end SignalY.PhysicsAngularMomentum

#print axioms SignalY.PhysicsAngularMomentum.cross_derivative
#print axioms SignalY.PhysicsAngularMomentum.opposite_force_torque
#print axioms SignalY.PhysicsAngularMomentum.relative_angular_rate
#print axioms SignalY.PhysicsAngularMomentum.central_zero_torque
#print axioms SignalY.PhysicsAngularMomentum.central_angular_constant
#print axioms SignalY.PhysicsAngularMomentum.perpendicular_to_angular
#print axioms SignalY.PhysicsAngularMomentum.opposite_noncentral_forces_have_nonzero_torque
