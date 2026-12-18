import PhysicsTwoBodyMomentum
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Ring

/-! PDF §8.7, p. 342 (printed p. 266). The two-body force equations are hypotheses.
Time independence is sufficient; the exact condition is zero explicit power along the path. -/
namespace SignalY.PhysicsTwoBodyEnergy

open SignalY.PhysicsTwoBodyMomentum

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def kinetic (m : ℝ) (v : E) : ℝ := m / 2 * ‖v‖ ^ 2

noncomputable def energy (M μ : ℝ) (vC vr : E) (potential : ℝ) : ℝ :=
  kinetic M vC + kinetic μ vr + potential

theorem kinetic_rate (m : ℝ) {v : ℝ → E} {s : Set ℝ} {t : ℝ} {a : E}
    (hv : HasDerivWithinAt v a s t) :
    HasDerivWithinAt (fun u => kinetic m (v u)) (m * (inner ℝ (v t) (a))) s t := by
  have h : HasDerivWithinAt (fun u => kinetic m (v u))
      (m / 2 * (2 * (inner ℝ (v t) (a)))) s t := hv.norm_sq.const_mul (m / 2)
  have coeff : m / 2 * (2 * (inner ℝ (v t) (a))) = m * (inner ℝ (v t) (a)) := by ring
  rwa [coeff] at h

theorem energy_balance {M μ dTime : ℝ} {vC vr : ℝ → E} {W : ℝ → ℝ}
    {s : Set ℝ} {t : ℝ} {aC ar g : E}
    (dvC : HasDerivWithinAt vC aC s t) (dvr : HasDerivWithinAt vr ar s t)
    (dW : HasDerivWithinAt W (dTime + (inner ℝ (g) (vr t))) s t)
    (centerForce : M • aC = 0) (relativeForce : μ • ar = -g) :
    HasDerivWithinAt (fun u => energy M μ (vC u) (vr u) (W u)) dTime s t := by
  have cPower : M * (inner ℝ (vC t) (aC)) = 0 := by
    rw [← real_inner_smul_right, centerForce, inner_zero_right]
  have rPower : μ * (inner ℝ (vr t) (ar)) = -(inner ℝ (g) (vr t)) := by
    rw [← real_inner_smul_right, relativeForce, inner_neg_right, real_inner_comm (vr t) g]
  have h : HasDerivWithinAt (fun u => energy M μ (vC u) (vr u) (W u))
      (M * (inner ℝ (vC t) (aC)) + μ * (inner ℝ (vr t) (ar)) + (dTime + (inner ℝ (g) (vr t)))) s t :=
    ((kinetic_rate M dvC).add (kinetic_rate μ dvr)).add dW
  rw [cPower, rPower] at h
  have cancel : 0 + -(inner ℝ (g) (vr t)) + (dTime + (inner ℝ (g) (vr t))) = dTime := by ring
  rwa [cancel] at h

theorem time_dependent_energy {M μ dTime : ℝ} {vC vr r : ℝ → E} {V : ℝ × E → ℝ}
    {D : (ℝ × E) →L[ℝ] ℝ} {s : Set ℝ} {t : ℝ} {aC ar g : E}
    (dr : HasDerivWithinAt r (vr t) s t)
    (dvC : HasDerivWithinAt vC aC s t) (dvr : HasDerivWithinAt vr ar s t)
    (dV : HasFDerivAt V D (t, r t))
    (split : ∀ dt dx, D (dt, dx) = dt * dTime + (inner ℝ (g) (dx)))
    (centerForce : M • aC = 0) (relativeForce : μ • ar = -g) :
    HasDerivWithinAt (fun u => energy M μ (vC u) (vr u) (V (u, r u))) dTime s t := by
  have path : HasDerivWithinAt (fun u => (u, r u)) (1, vr t) s t :=
    (hasDerivAt_id t).hasDerivWithinAt.prodMk dr
  have h : HasDerivWithinAt (fun u => V (u, r u)) (D (1, vr t)) s t :=
    dV.comp_hasDerivWithinAt t path
  rw [split, one_mul] at h
  exact energy_balance dvC dvr h centerForce relativeForce

/-- The center and relative force hypotheses are discharged by the checked
two-body momentum branch, rather than asserted again in the energy frame. -/
theorem time_dependent_from_two_body
    {mA mB dTime : ℝ} {A B vA vB : ℝ → E} {V : ℝ × E → ℝ}
    {D : (ℝ × E) →L[ℝ] ℝ} {s : Set ℝ} {t : ℝ} {aA aB g : E}
    (totalMass : mA + mB ≠ 0)
    (pA : HasDerivWithinAt A (vA t) s t) (pB : HasDerivWithinAt B (vB t) s t)
    (dvA : HasDerivWithinAt vA aA s t) (dvB : HasDerivWithinAt vB aB s t)
    (dV : HasFDerivAt V D (t, B t - A t))
    (split : ∀ dt dx, D (dt, dx) = dt * dTime + inner ℝ g dx)
    (forceA : mA • aA = g) (forceB : mB • aB = -g) :
    HasDerivWithinAt (fun u => energy (mA + mB) (reducedMass mA mB)
      (center mA mB (vA u) (vB u)) (vB u - vA u) (V (u, B u - A u))) dTime s t := by
  have pos : HasDerivWithinAt (fun u => B u - A u) (vB t - vA t) s t := pB.sub pA
  have vel : HasDerivWithinAt (fun u => vB u - vA u) (aB - aA) s t := dvB.sub dvA
  exact time_dependent_energy pos (center_derivative mA mB dvA dvB) vel dV split
    (by rw [center_acceleration_zero forceA forceB, smul_zero])
    (relative_acceleration totalMass forceA forceB)

theorem autonomous_energy_rate {M μ : ℝ} {vC vr r : ℝ → E} {V : E → ℝ}
    {s : Set ℝ} {t : ℝ} {aC ar g : E}
    (dr : HasDerivWithinAt r (vr t) s t)
    (dvC : HasDerivWithinAt vC aC s t) (dvr : HasDerivWithinAt vr ar s t)
    (dV : HasFDerivAt V (innerSL ℝ g) (r t))
    (centerForce : M • aC = 0) (relativeForce : μ • ar = -g) :
    HasDerivWithinAt (fun u => energy M μ (vC u) (vr u) (V (r u))) 0 s t := by
  have h : HasDerivWithinAt (fun u => V (r u)) (0 + (inner ℝ (g) (vr t))) s t := by
    have chain : HasDerivWithinAt (fun u => V (r u)) (inner ℝ g (vr t)) s t :=
      dV.comp_hasDerivWithinAt t dr
    simpa only [zero_add] using chain
  exact energy_balance dvC dvr h centerForce relativeForce

theorem zero_rate_conserves_on_interval {H : ℝ → ℝ} {s : Set ℝ}
    (interval : Convex ℝ s) (unique : UniqueDiffOn ℝ s)
    (h : ∀ t ∈ s, HasDerivWithinAt H 0 s t)
    {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) : H x = H y := by
  refine interval.is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
    (fun t ht => (h t ht).differentiableWithinAt) ?_ hx hy
  intro t ht
  have hF : HasFDerivWithinAt H (ContinuousLinearMap.toSpanSingleton ℝ (0 : ℝ)) s t :=
    (h t ht).hasFDerivWithinAt
  rw [hF.fderivWithin (unique t ht)]
  ext
  simp

/- With fixed trajectories, adding a spatially constant time term to the
potential shifts measured mechanical energy but not the spatial force. -/
omit [InnerProductSpace ℝ E] in
theorem energy_shift (M μ k oldPotential : ℝ) (vC vr : E) :
    energy M μ vC vr (oldPotential + k) = energy M μ vC vr oldPotential + k := by
  unfold energy
  ring

theorem zero_force_can_have_changing_energy :
    ∃ V : ℝ × ℝ → ℝ,
      (∀ t r1 r2, V (t, r1) = V (t, r2)) ∧
      (∀ t, HasDerivAt (fun u => energy 2 (1/2) (0 : ℝ) 0 (V (u, 0))) 1 t) ∧
      energy 2 (1/2) (0 : ℝ) 0 (V (0, 0)) = 0 ∧
      energy 2 (1/2) (0 : ℝ) 0 (V (1, 0)) = 1 := by
  refine ⟨Prod.fst, ?_, ?_, ?_, ?_⟩
  · intro t r1 r2
    rfl
  · intro t
    have h : HasDerivAt (fun u : ℝ => u) 1 t := hasDerivAt_id t
    simpa [energy, kinetic] using h
  · norm_num [energy, kinetic]
  · norm_num [energy, kinetic]

end SignalY.PhysicsTwoBodyEnergy

#print axioms SignalY.PhysicsTwoBodyEnergy.kinetic_rate
#print axioms SignalY.PhysicsTwoBodyEnergy.energy_balance
#print axioms SignalY.PhysicsTwoBodyEnergy.time_dependent_energy
#print axioms SignalY.PhysicsTwoBodyEnergy.time_dependent_from_two_body
#print axioms SignalY.PhysicsTwoBodyEnergy.autonomous_energy_rate
#print axioms SignalY.PhysicsTwoBodyEnergy.zero_rate_conserves_on_interval
#print axioms SignalY.PhysicsTwoBodyEnergy.energy_shift
#print axioms SignalY.PhysicsTwoBodyEnergy.zero_force_can_have_changing_energy
