/- Clocks are attached to the exact ordered legs admitted in §8.4. -/
namespace SignalY.ProofView.Chapter8Clock
open scoped Matrix
open PhysicsLorentzIntervals PhysicsFrameInvariant PhysicsProperTime
open SignalY.ProofView.Chapter8Chain
open SignalY.PhysicsCausalChains (steps terminal)

def legCoords (d : SignalY.PhysicsCausalChains.Event ℝ) :
    SignalY.PhysicsLorentzIntervals.Event := ![d.1, d.2, 0, 0]

noncomputable def stationaryLegs := (steps branchStart stationary).map legCoords
noncomputable def excursionLegs := (steps branchStart excursion).map legCoords

theorem same_ordered_legs :
    stationaryLegs = [![1, 0, 0, 0], ![1, 0, 0, 0]] ∧
    excursionLegs = [![1, 1/2, 0, 0], ![1, -1/2, 0, 0]] := by
  norm_num [stationaryLegs, excursionLegs, legCoords, steps, stationary, excursion,
    branchStart, branchEnd]

theorem stationary_clock : properTime 1 stationaryLegs = 2 := by
  rw [same_ordered_legs.1]
  norm_num [properTime, segmentTime, interval_coordinates]

theorem excursion_clock : properTime 1 excursionLegs = Real.sqrt 3 := by
  rw [same_ordered_legs.2]
  have sqrt_four : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp [properTime, segmentTime, interval_coordinates]
  norm_num
  rw [sqrt_four]
  ring

theorem same_arrival_different_clocks :
    terminal branchStart stationary = terminal branchStart excursion ∧
      properTime 1 excursionLegs < properTime 1 stationaryLegs := by
  refine ⟨exact_endpoints.1.trans exact_endpoints.2.symm, ?_⟩
  rw [excursion_clock, stationary_clock]
  apply (sq_lt_sq₀ (Real.sqrt_nonneg 3) (by norm_num)).mp
  rw [Real.sq_sqrt (by norm_num)]
  norm_num

theorem both_clocks_survive_boost :
    properTime 1 (stationaryLegs.map (fun r => boost *ᵥ r)) = 2 ∧
    properTime 1 (excursionLegs.map (fun r => boost *ᵥ r)) = Real.sqrt 3 :=
  ⟨(properTime_preserved boost_is_lorentz 1 stationaryLegs).trans stationary_clock,
    (properTime_preserved boost_is_lorentz 1 excursionLegs).trans excursion_clock⟩

end SignalY.ProofView.Chapter8Clock
#print axioms SignalY.ProofView.Chapter8Clock.same_ordered_legs
#print axioms SignalY.ProofView.Chapter8Clock.stationary_clock
#print axioms SignalY.ProofView.Chapter8Clock.excursion_clock
#print axioms SignalY.ProofView.Chapter8Clock.same_arrival_different_clocks
#print axioms SignalY.ProofView.Chapter8Clock.both_clocks_survive_boost
#eval ("SY_CH8_CLOCK_LIVE_OK" : String)
