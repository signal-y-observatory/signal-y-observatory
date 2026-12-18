namespace SignalY.ProofView.Chapter8Radial
open SignalY.PhysicsRadialPotential
open SignalY.PhysicsSweptArea (polar)
open SignalY.ProofView.Chapter8Area (r v central_motion)
open scoped Matrix

abbrev Space := EuclideanSpace ℝ (Fin 3)
noncomputable def orbitPoint (t : ℝ) : Space := WithLp.toLp 2 (r t)
noncomputable def quadratic (ρ : ℝ) : ℝ := ρ ^ 2 / 2

theorem unit_radius (t : ℝ) : ‖orbitPoint t‖ = 1 := by
  have h : ‖orbitPoint t‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [Fin.sum_univ_three, orbitPoint, r, polar, add_comm]
  have hfact : (‖orbitPoint t‖ - 1) * (‖orbitPoint t‖ + 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp hfact with hzero | hbad
  · linarith
  · linarith [norm_nonneg (orbitPoint t)]

theorem quadratic_slope (ρ : ℝ) : HasDerivAt quadratic ρ ρ := by
  have h : HasDerivAt (fun u : ℝ => u ^ 2 / 2) ((2 : ℝ) * ρ ^ (2 - 1 : ℕ) / 2) ρ :=
    (hasDerivAt_pow 2 ρ).div_const (2 : ℝ)
  have value : (2 : ℝ) * ρ ^ (2 - 1 : ℕ) / 2 = ρ := by ring
  rwa [value] at h

theorem orbit_gradient (t : ℝ) :
    HasFDerivAt (fun x : Space => quadratic ‖x‖) (innerSL ℝ (orbitPoint t)) (orbitPoint t) := by
  have nz : orbitPoint t ≠ 0 := by
    intro he
    have h := unit_radius t
    rw [he, norm_zero] at h
    norm_num at h
  have h := radial_derivative nz (quadratic_slope ‖orbitPoint t‖)
  rwa [unit_radius t, div_one, one_smul] at h

theorem force_matches_orbit (t : ℝ) :
    HasDerivAt v (fun i => (-orbitPoint t) i) t ∧
    r t ⨯₃ (fun i => orbitPoint t i) = 0 := by
  change HasDerivAt v (-r t) t ∧ r t ⨯₃ r t = 0
  exact ⟨(central_motion t).2.1, (central_motion t).2.2.2⟩

theorem quadratic_origin :
    HasFDerivAt (fun x : Space => quadratic ‖x‖) (0 : Space →L[ℝ] ℝ) 0 := by
  have h : HasFDerivAt (fun x : Space => (1/2 : ℝ) * ‖x‖ ^ 2)
      ((1/2 : ℝ) • (0 : Space →L[ℝ] ℝ)) 0 :=
    (squared_radius_is_smooth_at_origin (E := Space)).const_smul (1/2 : ℝ)
  rw [smul_zero] at h
  convert h using 1
  funext x
  unfold quadratic
  ring

theorem cusp_origin : ¬ DifferentiableAt ℝ (fun x : Space => ‖x‖) 0 :=
  identity_profile_fails_at_origin

end SignalY.ProofView.Chapter8Radial

#print axioms SignalY.ProofView.Chapter8Radial.unit_radius
#print axioms SignalY.ProofView.Chapter8Radial.quadratic_slope
#print axioms SignalY.ProofView.Chapter8Radial.orbit_gradient
#print axioms SignalY.ProofView.Chapter8Radial.force_matches_orbit
#print axioms SignalY.ProofView.Chapter8Radial.quadratic_origin
#print axioms SignalY.ProofView.Chapter8Radial.cusp_origin
#eval "SY_CH8_RADIAL_LIVE_OK"
