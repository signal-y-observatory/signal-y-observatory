import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! PDF §8.6, pp. 341–342. Dynamics are supplied, not derived from the affine lock. -/
namespace SignalY.PhysicsTwoBodyMomentum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def center (mA mB : ℝ) (A B : E) : E :=
  (mA / (mA + mB)) • A + (mB / (mA + mB)) • B

noncomputable def reducedMass (mA mB : ℝ) : ℝ := mA * mB / (mA + mB)

theorem weights_sum (mA mB : ℝ) (h : mA + mB ≠ 0) :
    mA / (mA + mB) + mB / (mA + mB) = 1 := by
  rw [← add_div, div_self h]

theorem recover_both_endpoints (mA mB : ℝ) (h : mA + mB ≠ 0) (A B : E) :
    center mA mB A B - (mB / (mA + mB)) • (B - A) = A ∧
    center mA mB A B + (mA / (mA + mB)) • (B - A) = B := by
  constructor
  · calc
      _ = (mA / (mA + mB)) • A + (mB / (mA + mB)) • A := by
        unfold center
        rw [smul_sub]
        abel
      _ = A := by rw [← add_smul, weights_sum _ _ h, one_smul]
  · calc
      _ = (mA / (mA + mB)) • B + (mB / (mA + mB)) • B := by
        unfold center
        rw [smul_sub]
        abel
      _ = B := by rw [← add_smul, weights_sum _ _ h, one_smul]

theorem center_derivative (mA mB : ℝ) {A B : ℝ → E} {s : Set ℝ} {t : ℝ} {vA vB : E}
    (hA : HasDerivWithinAt A vA s t) (hB : HasDerivWithinAt B vB s t) :
    HasDerivWithinAt (fun u => center mA mB (A u) (B u)) (center mA mB vA vB) s t :=
  (hA.const_smul (mA / (mA + mB))).add (hB.const_smul (mB / (mA + mB)))

theorem total_force_zero {mA mB : ℝ} {aA aB g : E}
    (forceA : mA • aA = g) (forceB : mB • aB = -g) :
    mA • aA + mB • aB = 0 := by rw [forceA, forceB, add_neg_cancel]

theorem center_acceleration_zero {mA mB : ℝ} {aA aB g : E}
    (forceA : mA • aA = g) (forceB : mB • aB = -g) :
    center mA mB aA aB = 0 := by
  have h (m : ℝ) (x : E) :
      (m / (mA + mB)) • x = (mA + mB)⁻¹ • (m • x) := by
    rw [smul_smul, div_eq_mul_inv, mul_comm]
  rw [center, h, h, ← smul_add, total_force_zero forceA forceB, smul_zero]

theorem relative_acceleration {mA mB : ℝ} {aA aB g : E} (h : mA + mB ≠ 0)
    (forceA : mA • aA = g) (forceB : mB • aB = -g) :
    reducedMass mA mB • (aB - aA) = -g := by
  have a : reducedMass mA mB = mB / (mA + mB) * mA := by unfold reducedMass; ring
  have b : reducedMass mA mB = mA / (mA + mB) * mB := by unfold reducedMass; ring
  calc
    _ = (mA / (mA + mB)) • (mB • aB) - (mB / (mA + mB)) • (mA • aA) := by
      rw [smul_sub, smul_smul, smul_smul, ← a, ← b]
    _ = (mA / (mA + mB)) • (-g) + (mB / (mA + mB)) • (-g) := by
      simp only [forceA, forceB, sub_eq_add_neg, smul_neg]
    _ = -g := by rw [← add_smul, weights_sum _ _ h, one_smul]

theorem momentum_constant {mA mB : ℝ} {vA vB aA aB g : ℝ → E} {s : Set ℝ}
    (interval : Convex ℝ s) (unique : UniqueDiffOn ℝ s)
    (hA : ∀ t ∈ s, HasDerivWithinAt vA (aA t) s t)
    (hB : ∀ t ∈ s, HasDerivWithinAt vB (aB t) s t)
    (forceA : ∀ t ∈ s, mA • aA t = g t)
    (forceB : ∀ t ∈ s, mB • aB t = -g t)
    {t u : ℝ} (ht : t ∈ s) (hu : u ∈ s) :
    mA • vA t + mB • vB t = mA • vA u + mB • vB u := by
  have h (x : ℝ) (hx : x ∈ s) :
      HasDerivWithinAt (fun y => mA • vA y + mB • vB y) 0 s x := by
    have balance : HasDerivWithinAt (fun y => mA • vA y + mB • vB y)
        (mA • aA x + mB • aB x) s x := ((hA x hx).const_smul mA).add ((hB x hx).const_smul mB)
    rwa [total_force_zero (forceA x hx) (forceB x hx)] at balance
  refine interval.is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
    (fun x hx => (h x hx).differentiableWithinAt) ?_ ht hu
  intro x hx
  have hF : HasFDerivWithinAt (fun y => mA • vA y + mB • vB y)
      (ContinuousLinearMap.toSpanSingleton ℝ (0 : E)) s x := (h x hx).hasFDerivWithinAt
  rw [hF.fderivWithin (unique x hx)]
  ext
  simp

theorem kinetic_split {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (mA mB : ℝ) (h : mA + mB ≠ 0) (vC vr : F) :
    mA / 2 * ‖vC - (mB / (mA + mB)) • vr‖ ^ 2 +
        mB / 2 * ‖vC + (mA / (mA + mB)) • vr‖ ^ 2 =
      (mA + mB) / 2 * ‖vC‖ ^ 2 + reducedMass mA mB / 2 * ‖vr‖ ^ 2 := by
  rw [norm_sub_sq_real, norm_add_sq_real]
  simp only [real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, reducedMass]
  field_simp
  ring

theorem momentum_zero_with_moving_displacement :
    ∃ A B vA vB : ℝ → ℝ,
      (∀ t, HasDerivAt A (vA t) t ∧ HasDerivAt B (vB t) t ∧
        HasDerivAt vA 1 t ∧ HasDerivAt vB (-1) t ∧ vA t + vB t = 0) ∧
      B 0 - A 0 = 2 ∧ B 1 - A 1 = 1 := by
  refine ⟨fun t => t ^ 2 / 2, fun t => 2 - t ^ 2 / 2, fun t => t, fun t => -t, ?_, by norm_num, by norm_num⟩
  intro t
  have hA : HasDerivAt (fun t : ℝ => t ^ 2 / 2) t t := by
    have deriv : HasDerivAt (fun u : ℝ => u ^ 2 / 2) ((2 : ℝ) * t ^ (2-1 : ℕ) * 1 / 2) t :=
      ((hasDerivAt_id t).pow 2).div_const 2
    have value : (2 : ℝ) * t ^ (2-1 : ℕ) * 1 / 2 = t := by ring
    rwa [value] at deriv
  have hB : HasDerivAt (fun t : ℝ => 2 - t ^ 2 / 2) (-t) t := by
    have deriv : HasDerivAt (fun u : ℝ => 2 - u ^ 2 / 2) ((0 : ℝ) - t) t :=
      (hasDerivAt_const t (2 : ℝ)).sub hA
    rwa [zero_sub] at deriv
  exact ⟨hA, hB, hasDerivAt_id t, (hasDerivAt_id t).neg, add_neg_cancel t⟩

end SignalY.PhysicsTwoBodyMomentum

#print axioms SignalY.PhysicsTwoBodyMomentum.weights_sum
#print axioms SignalY.PhysicsTwoBodyMomentum.recover_both_endpoints
#print axioms SignalY.PhysicsTwoBodyMomentum.center_derivative
#print axioms SignalY.PhysicsTwoBodyMomentum.total_force_zero
#print axioms SignalY.PhysicsTwoBodyMomentum.center_acceleration_zero
#print axioms SignalY.PhysicsTwoBodyMomentum.relative_acceleration
#print axioms SignalY.PhysicsTwoBodyMomentum.momentum_constant
#print axioms SignalY.PhysicsTwoBodyMomentum.kinetic_split
#print axioms SignalY.PhysicsTwoBodyMomentum.momentum_zero_with_moving_displacement
