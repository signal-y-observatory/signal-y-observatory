namespace SignalY.ProofView.Chapter8Equilibrium
open SignalY.PhysicsRelativeEquilibrium
open SignalY.PhysicsTwoBodyEnergy
open SignalY.ProofView.Chapter8Momentum (A B)
open SignalY.ProofView.Chapter8Energy (H energy_value)

theorem zero_field_unique : UniqueRelativeFrom (E := ℝ) Set.univ 1 (fun _ => 0) 0 := by
  intro r v a R V Ac first second hPos hVel
  have velocity_constant (r v a : ℝ → ℝ)
      (h : SolvesRelative Set.univ 1 (fun _ => 0) r v a) (t : ℝ) : v t = v 0 := by
    refine zero_rate_conserves_on_interval convex_univ uniqueDiffOn_univ ?_
      (Set.mem_univ t) (Set.mem_univ 0)
    intro u hu
    have ha : a u = 0 := by simpa only [one_smul, neg_zero] using (h u hu).2.2
    simpa only [ha] using (h u hu).2.1
  have sameVel (t : ℝ) : v t = V t :=
    (velocity_constant r v a first t).trans (hVel.trans (velocity_constant R V Ac second t).symm)
  have slope : ∀ u ∈ (Set.univ : Set ℝ),
      HasDerivWithinAt (fun t => r t - R t) 0 Set.univ u := by
    intro u hu
    have h : HasDerivWithinAt (fun t => r t - R t) (v u - V u) Set.univ u :=
      (first u hu).1.sub (second u hu).1
    rwa [sameVel u, sub_self] at h
  intro t ht
  have same := zero_rate_conserves_on_interval convex_univ uniqueDiffOn_univ slope ht (Set.mem_univ 0)
  exact sub_eq_zero.mp (by simpa only [hPos, sub_self] using same)

theorem unique_case_stays_fixed (r v a : ℝ → ℝ)
    (h : SolvesRelative Set.univ 1 (fun _ => 0) r v a)
    (p : r 0 = 0) (w : v 0 = 0) (t : ℝ) : r t = 0 :=
  zero_initial_stays_fixed_under_uniqueness h zero_field_unique p w rfl t (Set.mem_univ t)

theorem root_law_admits_both :
    SolvesRelative Set.univ 1 squareRootForce (fun _ => 0) (fun _ => 0) (fun _ => 0) ∧
    SolvesRelative Set.univ 1 squareRootForce (fun t => t ^ 4)
      (fun t => 4 * t ^ 3) (fun t => 12 * t ^ 2) := by
  exact ⟨rest_solution (by norm_num [squareRootForce]), fourth_power_solution⟩

theorem same_start_different_end :
    squareRootForce 0 = 0 ∧ (0 : ℝ) ^ 4 = 0 ∧ 4 * (0 : ℝ) ^ 3 = 0 ∧
      (1 : ℝ) ^ 4 = 1 ∧ ¬ UniqueRelativeFrom Set.univ 1 squareRootForce 0 := by
  refine ⟨?_, ?_, ?_, ?_, zero_initial_does_not_imply_uniqueness⟩ <;>
    norm_num [squareRootForce]

theorem checked_energy_does_not_freeze_the_previous_pair :
    H 0 0 = H 0 1 ∧ B 0 - A 0 = 2 ∧ B 1 - A 1 = 1 := by
  refine ⟨?_, SignalY.ProofView.Chapter8Momentum.exact_frames.2.2.1,
    SignalY.ProofView.Chapter8Momentum.exact_frames.2.2.2.2.2⟩
  norm_num [energy_value]

end SignalY.ProofView.Chapter8Equilibrium

#print axioms SignalY.ProofView.Chapter8Equilibrium.zero_field_unique
#print axioms SignalY.ProofView.Chapter8Equilibrium.unique_case_stays_fixed
#print axioms SignalY.ProofView.Chapter8Equilibrium.root_law_admits_both
#print axioms SignalY.ProofView.Chapter8Equilibrium.same_start_different_end
#print axioms SignalY.ProofView.Chapter8Equilibrium.checked_energy_does_not_freeze_the_previous_pair
#eval "SY_CH8_EQUILIBRIUM_LIVE_OK"
