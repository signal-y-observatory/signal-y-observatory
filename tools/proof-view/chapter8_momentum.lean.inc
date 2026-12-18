namespace SignalY.ProofView.Chapter8Momentum
open SignalY.PhysicsTwoBodyMomentum

noncomputable def A (t : ℝ) : ℝ := t ^ 2 / 2
noncomputable def B (t : ℝ) : ℝ := 2 - t ^ 2 / 2
def vA (t : ℝ) : ℝ := t
def vB (t : ℝ) : ℝ := -t

theorem exact_motion (t : ℝ) :
    HasDerivAt A (vA t) t ∧ HasDerivAt B (vB t) t ∧
      HasDerivAt vA 1 t ∧ HasDerivAt vB (-1) t := by
  have hA : HasDerivAt (fun t : ℝ => t ^ 2 / 2) t t := by
    have deriv : HasDerivAt (fun u : ℝ => u ^ 2 / 2) ((2 : ℝ) * t ^ (2-1 : ℕ) * 1 / 2) t :=
      ((hasDerivAt_id t).pow 2).div_const 2
    have value : (2 : ℝ) * t ^ (2-1 : ℕ) * 1 / 2 = t := by ring
    rwa [value] at deriv
  have hB : HasDerivAt (fun t : ℝ => 2 - t ^ 2 / 2) (-t) t := by
    have deriv : HasDerivAt (fun u : ℝ => 2 - u ^ 2 / 2) ((0 : ℝ) - t) t :=
      (hasDerivAt_const t (2 : ℝ)).sub hA
    rwa [zero_sub] at deriv
  exact ⟨hA, hB, hasDerivAt_id t, (hasDerivAt_id t).neg⟩

theorem force_balance :
    (1 : ℝ) • (1 : ℝ) + (1 : ℝ) • (-1 : ℝ) = 0 ∧
      reducedMass (1 : ℝ) 1 • ((-1 : ℝ) - 1) = -1 := by
  have hA : (1 : ℝ) • (1 : ℝ) = (1 : ℝ) := one_smul ℝ _
  have hB : (1 : ℝ) • (-1 : ℝ) = (-1 : ℝ) := one_smul ℝ _
  exact ⟨total_force_zero hA hB, relative_acceleration (by norm_num) hA hB⟩

theorem zero_momentum (t : ℝ) : vA t + vB t = 0 := by simp [vA, vB]

theorem exact_frames :
    A 0 = 0 ∧ B 0 = 2 ∧ B 0 - A 0 = 2 ∧
      A 1 = 1/2 ∧ B 1 = 3/2 ∧ B 1 - A 1 = 1 := by
  norm_num [A, B]

theorem center_and_recovery (t : ℝ) :
    center 1 1 (A t) (B t) = 1 ∧
      1 - (B t - A t) / 2 = A t ∧ 1 + (B t - A t) / 2 = B t := by
  have h : center 1 1 (A t) (B t) = 1 := by
    simp only [center, smul_eq_mul, A, B]
    ring
  have recover := recover_both_endpoints (1 : ℝ) 1 (by norm_num) (A t) (B t)
  rw [h] at recover
  refine ⟨h, ?_, ?_⟩
  · convert recover.1 using 1
    rw [smul_eq_mul]
    ring
  · convert recover.2 using 1
    rw [smul_eq_mul]
    ring

theorem momentum_cannot_recover_gap :
    ¬ ∃ read : ℝ → ℝ, ∀ t, read (vA t + vB t) = B t - A t := by
  rintro ⟨read, hr⟩
  have h0 := hr 0
  have h1 := hr 1
  rw [zero_momentum, exact_frames.2.2.1] at h0
  rw [zero_momentum, exact_frames.2.2.2.2.2] at h1
  linarith

end SignalY.ProofView.Chapter8Momentum

#print axioms SignalY.ProofView.Chapter8Momentum.exact_motion
#print axioms SignalY.ProofView.Chapter8Momentum.force_balance
#print axioms SignalY.ProofView.Chapter8Momentum.zero_momentum
#print axioms SignalY.ProofView.Chapter8Momentum.exact_frames
#print axioms SignalY.ProofView.Chapter8Momentum.center_and_recovery
#print axioms SignalY.ProofView.Chapter8Momentum.momentum_cannot_recover_gap
#eval "SY_CH8_MOMENTUM_LIVE_OK"
