/- This checked input is appended to PhysicsRelationalKinematics.lean.
   The viewer verifies both complete source pins and checks the result at trust zero. -/
namespace SignalY.ProofView.Chapter8Relative
open PhysicsRelationalKinematics

def A (t : ℝ) : ℝ := t
def B (t : ℝ) : ℝ := t + 2

theorem endpoint_rows : A 0 = 0 ∧ B 0 = 2 ∧ A 1 = 1 ∧ B 1 = 3 := by
  norm_num [A, B]

theorem a_rate (t : ℝ) : HasDerivWithinAt A 1 Set.univ t :=
  (hasDerivAt_id t).hasDerivWithinAt

theorem b_rate (t : ℝ) : HasDerivWithinAt B 1 Set.univ t :=
  ((hasDerivAt_id t).add_const 2).hasDerivWithinAt

theorem relative_rate (t : ℝ) : HasDerivWithinAt (fun u => B u - A u) (0 : ℝ) Set.univ t := by
  simpa only [sub_self] using relative_velocity (a_rate t) (b_rate t)

theorem held_gap (t : ℝ) : B t - A t = 2 := by
  have h := (constant_relation_iff_equal_velocities
    (A := A) (B := B) (vA := fun _ => (1 : ℝ)) (vB := fun _ => (1 : ℝ))
    (s := Set.univ) convex_univ uniqueDiffOn_univ
    (fun u _ => a_rate u) (fun u _ => b_rate u)).2 (fun _ _ => rfl)
  have h0 : B 0 - A 0 = 2 := by norm_num [A,B]
  exact (h t (Set.mem_univ t) 0 (Set.mem_univ 0)).trans h0

theorem singleton_gate :
    ∃ A B : ℝ → ℝ,
      (∀ x ∈ ({0} : Set ℝ), ∀ y ∈ ({0} : Set ℝ), B x - A x = B y - A y) ∧
      HasDerivAt A 0 0 ∧ HasDerivAt B 1 0 :=
  singleton_does_not_determine_ambient_velocity

end SignalY.ProofView.Chapter8Relative
#print axioms SignalY.ProofView.Chapter8Relative.endpoint_rows
#print axioms SignalY.ProofView.Chapter8Relative.a_rate
#print axioms SignalY.ProofView.Chapter8Relative.b_rate
#print axioms SignalY.ProofView.Chapter8Relative.relative_rate
#print axioms SignalY.ProofView.Chapter8Relative.held_gap
#print axioms SignalY.ProofView.Chapter8Relative.singleton_gate
#eval ("SY_CH8_RELATIVE_LIVE_OK" : String)
