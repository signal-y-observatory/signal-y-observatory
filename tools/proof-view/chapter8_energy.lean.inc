namespace SignalY.ProofView.Chapter8Energy
open SignalY.PhysicsTwoBodyMomentum SignalY.PhysicsTwoBodyEnergy
open SignalY.ProofView.Chapter8Momentum

noncomputable def potential (k : ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.snd ℝ ℝ ℝ + k • ContinuousLinearMap.fst ℝ ℝ ℝ

noncomputable def K (t : ℝ) : ℝ :=
  kinetic 2 (center 1 1 (vA t) (vB t)) +
    kinetic (reducedMass 1 1) (vB t - vA t)

noncomputable def H (k t : ℝ) : ℝ :=
  energy 2 (reducedMass 1 1) (center 1 1 (vA t) (vB t))
    (vB t - vA t) (potential k (t, B t - A t))

theorem potential_split (k dt dx : ℝ) : potential k (dt, dx) = dx + k * dt := by
  simp [potential]

theorem spatial_change_independent (k t x y : ℝ) :
    potential k (t, y) - potential k (t, x) = y - x := by
  rw [potential_split, potential_split]
  ring

theorem kinetic_path (t : ℝ) : K t = t ^ 2 := by
  have h : center 1 1 (vA t) (vB t) = 0 := by
    simp only [center, vA, vB, smul_eq_mul]
    ring
  rw [K, h]
  simp only [kinetic, reducedMass, vA, vB, Real.norm_eq_abs, sq_abs]
  ring

theorem balance_rate (k t : ℝ) : HasDerivAt (H k) k t := by
  obtain ⟨pA, pB, dA, dB⟩ := exact_motion t
  have fA : (1 : ℝ) • (1 : ℝ) = (1 : ℝ) := one_smul ℝ _
  have fB : (1 : ℝ) • (-1 : ℝ) = (-1 : ℝ) := one_smul ℝ _
  have split : ∀ dt dx : ℝ, potential k (dt, dx) = dt * k + inner ℝ (1 : ℝ) dx := by
    intro dt dx
    rw [potential_split, Real.inner_apply]
    ring
  have h := time_dependent_from_two_body (s := Set.univ) (by norm_num)
    pA.hasDerivWithinAt pB.hasDerivWithinAt dA.hasDerivWithinAt dB.hasDerivWithinAt
    (potential k).hasFDerivAt split fA fB
  have hAt := h.hasDerivAt Filter.univ_mem
  norm_num [H] at hAt ⊢
  exact hAt

theorem energy_value (k t : ℝ) : H k t = 2 + k * t := by
  change K t + potential k (t, B t - A t) = _
  rw [kinetic_path, potential_split]
  unfold A B
  ring

theorem exact_frames :
    K 0 = 0 ∧ K 1 = 1 ∧ potential 0 (0, B 0 - A 0) = 2 ∧
    potential 0 (1, B 1 - A 1) = 1 ∧ H 0 0 = 2 ∧ H 0 1 = 2 ∧
    potential 1 (1, B 1 - A 1) = 2 ∧ H 1 0 = 2 ∧ H 1 1 = 3 := by
  norm_num [kinetic_path, potential_split, energy_value, A, B]

end SignalY.ProofView.Chapter8Energy

#print axioms SignalY.ProofView.Chapter8Energy.potential_split
#print axioms SignalY.ProofView.Chapter8Energy.spatial_change_independent
#print axioms SignalY.ProofView.Chapter8Energy.kinetic_path
#print axioms SignalY.ProofView.Chapter8Energy.balance_rate
#print axioms SignalY.ProofView.Chapter8Energy.energy_value
#print axioms SignalY.ProofView.Chapter8Energy.exact_frames
#eval "SY_CH8_ENERGY_LIVE_OK"
