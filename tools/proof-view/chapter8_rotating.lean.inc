import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/- Appended after both checked Chapter 8 sources and the §8.1 live case. -/
namespace SignalY.ProofView.Chapter8Rotating
open SignalY.ProofView.Chapter8Relative (A B)
open PhysicsRotatingFrames

noncomputable def framed (theta : ℝ) (c : ℝ × ℝ) (x : ℝ) : ℝ × ℝ :=
  planarTurn theta (x - c.1, -c.2)

theorem same_named_pair (theta t : ℝ) (c : ℝ × ℝ) :
    framed theta c (B t) - framed theta c (A t) = planarTurn theta (2, 0) := by
  apply Prod.ext <;> simp [framed, planarTurn, A, B] <;> ring

theorem coordinate_velocity (t : ℝ) :
    HasDerivAt (fun theta => framed theta (0, 0) (B t) - framed theta (0, 0) (A t))
      ((0, 2) : ℝ × ℝ) 0 := by
  simp_rw [same_named_pair]
  simpa [planarTurn] using
    (((Real.hasDerivAt_cos (0 : ℝ)).mul_const 2).prodMk
      ((Real.hasDerivAt_sin (0 : ℝ)).mul_const 2))

theorem source_rate_zero (t : ℝ) :
    HasDerivWithinAt (fun u => B u - A u) (0 : ℝ) Set.univ t :=
  SignalY.ProofView.Chapter8Relative.relative_rate t

theorem length_sq_four (theta : ℝ) :
    (planarTurn theta (2, 0)).1 ^ 2 + (planarTurn theta (2, 0)).2 ^ 2 = 4 := by
  rw [planarTurn_retains_squared_length]
  norm_num

theorem two_directions :
    planarTurn 0 (2, 0) = (2, 0) ∧
      planarTurn (Real.pi / 2) (2, 0) = (0, 2) := by
  simp [planarTurn, Real.sin_pi_div_two, Real.cos_pi_div_two]

theorem length_does_not_select_direction :
    planarTurn 0 (2, 0) ≠ planarTurn (Real.pi / 2) (2, 0) ∧
    (planarTurn 0 (2, 0)).1 ^ 2 + (planarTurn 0 (2, 0)).2 ^ 2 =
      (planarTurn (Real.pi / 2) (2, 0)).1 ^ 2 +
        (planarTurn (Real.pi / 2) (2, 0)).2 ^ 2 := by
  refine ⟨?_, (length_sq_four 0).trans (length_sq_four (Real.pi / 2)).symm⟩
  rw [two_directions.1, two_directions.2]
  intro h
  have he := congrArg Prod.fst h
  norm_num at he

end SignalY.ProofView.Chapter8Rotating
#print axioms SignalY.ProofView.Chapter8Rotating.same_named_pair
#print axioms SignalY.ProofView.Chapter8Rotating.coordinate_velocity
#print axioms SignalY.ProofView.Chapter8Rotating.source_rate_zero
#print axioms SignalY.ProofView.Chapter8Rotating.length_sq_four
#print axioms SignalY.ProofView.Chapter8Rotating.two_directions
#print axioms SignalY.ProofView.Chapter8Rotating.length_does_not_select_direction
#eval ("SY_CH8_ROTATING_LIVE_OK" : String)
