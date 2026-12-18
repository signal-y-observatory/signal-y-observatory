/- Appended after the first three live cases and the causal-chain source. -/
namespace SignalY.ProofView.Chapter8Chain
open PhysicsCausalChains
open SignalY.ProofView.Chapter8Minkowski (delta unboosted_readout)

def branchStart : Event ℝ := (0, 0)
def branchEnd : Event ℝ := (2, 0)
def stationary : List (Event ℝ) := [(1, 0), branchEnd]
noncomputable def excursion : List (Event ℝ) := [(1, 1 / 2), branchEnd]

theorem spacelike_pair_stays_out (t ct : ℝ) :
    ¬ FutureCausal (((delta 0 t ct) 0, (delta 0 t ct) 1) : Event ℝ) := by
  rw [unboosted_readout]
  norm_num [FutureCausal, Real.norm_eq_abs]

theorem stationary_timelike :
    ∀ r ∈ steps branchStart stationary, FutureTimelike r := by
  intro r hr
  simp only [branchStart, branchEnd, stationary, steps, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;> norm_num [FutureTimelike, Real.norm_eq_abs]

theorem excursion_timelike :
    ∀ r ∈ steps branchStart excursion, FutureTimelike r := by
  intro r hr
  simp only [branchStart, branchEnd, excursion, steps, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;> norm_num [FutureTimelike, Real.norm_eq_abs]

theorem exact_endpoints :
    terminal branchStart stationary = branchEnd ∧ terminal branchStart excursion = branchEnd :=
  ⟨rfl, rfl⟩

theorem telescope_both :
    (steps branchStart stationary).sum = branchEnd - branchStart ∧
    (steps branchStart excursion).sum = branchEnd - branchStart := by
  exact ⟨(telescope branchStart stationary).trans (congrArg (fun p => p - branchStart) exact_endpoints.1),
    (telescope branchStart excursion).trans (congrArg (fun p => p - branchStart) exact_endpoints.2)⟩

theorem same_endpoints_different_midpoints :
    stationary.headD branchStart = (1, 0) ∧
    excursion.headD branchStart = (1, 1 / 2) ∧
    stationary.headD branchStart ≠ excursion.headD branchStart := by
  refine ⟨rfl, rfl, ?_⟩
  intro h
  have hs := congrArg Prod.snd h
  change (0 : ℝ) = 1 / 2 at hs
  norm_num at hs

theorem future_endpoints :
    FutureCausal (branchEnd - branchStart) := by
  rw [← exact_endpoints.1]
  exact future_chain branchStart stationary
    (fun r hr => le_of_lt (stationary_timelike r hr))

end SignalY.ProofView.Chapter8Chain
#print axioms SignalY.ProofView.Chapter8Chain.spacelike_pair_stays_out
#print axioms SignalY.ProofView.Chapter8Chain.stationary_timelike
#print axioms SignalY.ProofView.Chapter8Chain.excursion_timelike
#print axioms SignalY.ProofView.Chapter8Chain.exact_endpoints
#print axioms SignalY.ProofView.Chapter8Chain.telescope_both
#print axioms SignalY.ProofView.Chapter8Chain.same_endpoints_different_midpoints
#print axioms SignalY.ProofView.Chapter8Chain.future_endpoints
#eval ("SY_CH8_CHAIN_LIVE_OK" : String)
