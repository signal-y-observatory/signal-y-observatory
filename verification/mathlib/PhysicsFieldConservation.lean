import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin

/-! R130 §8.12: the four-dimensional coordinate contraction at one point.
A jet records tensor values and first partial derivatives, so a pointwise
equality of values cannot stand in for a differentiable field equation. -/
namespace SignalY.PhysicsFieldConservation

open scoped BigOperators

abbrev Ix := Fin 4
abbrev Tensor := Ix → Ix → ℝ
abbrev Connection := Ix → Ix → Ix → ℝ

@[ext] structure Jet where
  val : Tensor
  derivValue : Connection

def Jet.zero : Jet := ⟨0, 0⟩

def Jet.add (a b : Jet) : Jet :=
  ⟨fun i j => a.val i j + b.val i j, fun r i j => a.derivValue r i j + b.derivValue r i j⟩

def Jet.scale (k : ℝ) (a : Jet) : Jet :=
  ⟨fun i j => k * a.val i j, fun r i j => k * a.derivValue r i j⟩

def Jet.scaleBy (k : ℝ) (dk : Ix → ℝ) (a : Jet) : Jet :=
  ⟨fun i j => k * a.val i j, fun r i j => k * a.derivValue r i j + dk r * a.val i j⟩

noncomputable def einstein (ricci g : Jet) (R : ℝ) (dR : Ix → ℝ) : Jet :=
  ricci.add (g.scaleBy (-R / 2) (fun r => -dR r / 2))

/-- Gamma r i l denotes the coefficient with upper index l and lower indices r,i. -/
def cov (Gamma : Connection) (a : Jet) (r i j : Ix) : ℝ :=
  a.derivValue r i j - ∑ l, (Gamma r i l * a.val l j + Gamma r j l * a.val i l)

def divergence (gInv : Tensor) (Gamma : Connection) (a : Jet) (j : Ix) : ℝ :=
  ∑ i, ∑ r, gInv i r * cov Gamma a r i j

theorem cov_add (Gamma : Connection) (a b : Jet) (r i j : Ix) :
    cov Gamma (a.add b) r i j = cov Gamma a r i j + cov Gamma b r i j := by
  simp only [cov, Jet.add, mul_add, Finset.sum_add_distrib]
  ring

theorem cov_scale (Gamma : Connection) (k : ℝ) (a : Jet) (r i j : Ix) :
    cov Gamma (a.scale k) r i j = k * cov Gamma a r i j := by
  have h : (∑ l, (Gamma r i l * (k * a.val l j) + Gamma r j l * (k * a.val i l))) =
      k * ∑ l, (Gamma r i l * a.val l j + Gamma r j l * a.val i l) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    ring
  simp only [cov, Jet.scale, h]
  ring

theorem cov_scaleBy (Gamma : Connection) (k : ℝ) (dk : Ix → ℝ) (a : Jet) (r i j : Ix) :
    cov Gamma (a.scaleBy k dk) r i j = k * cov Gamma a r i j + dk r * a.val i j := by
  rw [← cov_scale]
  simp only [cov, Jet.scale, Jet.scaleBy]
  ring

theorem div_add (gInv : Tensor) (Gamma : Connection) (a b : Jet) (j : Ix) :
    divergence gInv Gamma (a.add b) j =
      divergence gInv Gamma a j + divergence gInv Gamma b j := by
  simp only [divergence, cov_add, mul_add, Finset.sum_add_distrib]

theorem div_scale (gInv : Tensor) (Gamma : Connection) (k : ℝ) (a : Jet) (j : Ix) :
    divergence gInv Gamma (a.scale k) j = k * divergence gInv Gamma a j := by
  unfold divergence
  simp only [cov_scale, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro r _
  ring

theorem constant_lambda_conservation
    (gInv : Tensor) (Gamma : Connection) (ricci g stress : Jet)
    (R : ℝ) (dR : Ix → ℝ) (Lambda coupling : ℝ) (hc : coupling ≠ 0)
    (bianchi : ∀ j, divergence gInv Gamma (einstein ricci g R dR) j = 0)
    (metric : ∀ r i j, cov Gamma g r i j = 0)
    (field : (einstein ricci g R dR).add (g.scale Lambda) = stress.scale coupling) :
    ∀ j, divergence gInv Gamma stress j = 0 := by
  intro j
  have hg : divergence gInv Gamma g j = 0 := by simp [divergence, metric]
  have h := congrArg (fun q => divergence gInv Gamma q j) field
  change divergence gInv Gamma ((einstein ricci g R dR).add (g.scale Lambda)) j =
    divergence gInv Gamma (stress.scale coupling) j at h
  rw [div_add, div_scale, div_scale, bianchi j, hg, mul_zero, add_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left hc

def gradientContribution (gInv g : Tensor) (dLambda : Ix → ℝ) (j : Ix) : ℝ :=
  ∑ i, ∑ r, gInv i r * (dLambda r * g i j)

theorem gradient_contraction (gInv g : Tensor) (q : Ix → ℝ) (j : Ix)
    (inverse : ∀ r j, (∑ i, gInv i r * g i j) = if r = j then 1 else 0) :
    gradientContribution gInv g q j = q j := by
  unfold gradientContribution
  rw [Finset.sum_comm]
  calc
    _ = ∑ r, q r * (∑ i, gInv i r * g i j) := by
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by simp [inverse, Finset.sum_ite_eq', mul_ite]

theorem variable_lambda_residue
    (gInv : Tensor) (Gamma : Connection) (ricci g stress : Jet)
    (R : ℝ) (dR : Ix → ℝ) (Lambda coupling : ℝ) (dLambda : Ix → ℝ)
    (bianchi : ∀ j, divergence gInv Gamma (einstein ricci g R dR) j = 0)
    (metric : ∀ r i j, cov Gamma g r i j = 0)
    (field : (einstein ricci g R dR).add (g.scaleBy Lambda dLambda) =
      stress.scale coupling) (j : Ix) :
    coupling * divergence gInv Gamma stress j = gradientContribution gInv g.val dLambda j := by
  have hg : divergence gInv Gamma (g.scaleBy Lambda dLambda) j =
      gradientContribution gInv g.val dLambda j := by
    simp [divergence, gradientContribution, cov_scaleBy, metric]
  have h := congrArg (fun q => divergence gInv Gamma q j) field
  change divergence gInv Gamma
    ((einstein ricci g R dR).add (g.scaleBy Lambda dLambda)) j =
    divergence gInv Gamma (stress.scale coupling) j at h
  rw [div_add, div_scale, bianchi j, hg, zero_add] at h
  exact h.symm

def eta (i j : Ix) : ℝ := if i = j then (if i = 0 then 1 else -1) else 0
def flatMetric : Jet := ⟨eta, 0⟩
def timeGradient (r : Ix) : ℝ := if r = 0 then 1 else 0

theorem flat_metric_compatible (r i j : Ix) : cov 0 flatMetric r i j = 0 := by
  simp [cov, flatMetric]

theorem zero_einstein_on_flat :
    einstein Jet.zero flatMetric 0 0 = Jet.zero := by
  ext <;> simp [einstein, Jet.zero, Jet.add, Jet.scaleBy, flatMetric]

theorem flat_variable_lambda_field :
    (einstein Jet.zero flatMetric 0 0).add (flatMetric.scaleBy 0 timeGradient) =
      (flatMetric.scaleBy 0 timeGradient).scale 1 := by
  rw [zero_einstein_on_flat]
  ext <;> simp [Jet.zero, Jet.add, Jet.scale]

/-- At the origin use Lambda=t, coupling 1, G=0 and T=Lambda*g.
The field jets match and the metric is compatible, but divergence is nonzero. -/
theorem variable_lambda_nonconservation :
    divergence eta 0 (flatMetric.scaleBy 0 timeGradient) 0 = 1 := by
  have h := variable_lambda_residue eta 0 Jet.zero flatMetric
    (flatMetric.scaleBy 0 timeGradient) 0 0 0 1 timeGradient
    (by intro j; rw [zero_einstein_on_flat]; simp [divergence, cov, Jet.zero])
    flat_metric_compatible flat_variable_lambda_field 0
  rw [one_mul] at h
  rw [h]
  norm_num [gradientContribution, flatMetric, eta, timeGradient, Fin.sum_univ_succ]

end SignalY.PhysicsFieldConservation

#print axioms SignalY.PhysicsFieldConservation.cov_add
#print axioms SignalY.PhysicsFieldConservation.cov_scale
#print axioms SignalY.PhysicsFieldConservation.cov_scaleBy
#print axioms SignalY.PhysicsFieldConservation.div_add
#print axioms SignalY.PhysicsFieldConservation.div_scale
#print axioms SignalY.PhysicsFieldConservation.constant_lambda_conservation
#print axioms SignalY.PhysicsFieldConservation.gradient_contraction
#print axioms SignalY.PhysicsFieldConservation.variable_lambda_residue
#print axioms SignalY.PhysicsFieldConservation.flat_metric_compatible
#print axioms SignalY.PhysicsFieldConservation.zero_einstein_on_flat
#print axioms SignalY.PhysicsFieldConservation.flat_variable_lambda_field
#print axioms SignalY.PhysicsFieldConservation.variable_lambda_nonconservation
