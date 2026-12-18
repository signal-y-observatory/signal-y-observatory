import Mathlib.Analysis.Calculus.MeanValue

/-! Chapter 8.1 of the 406-R130 proof-link PDF (PDF p. 339, printed p. 263).
This is kinematics on a supplied time domain, not a dynamics law. -/

namespace SignalY.PhysicsRelationalKinematics

theorem shared_translation {E : Type*} [AddCommGroup E] (A B d : E) :
    (B + d) - (A + d) = B - A := by abel

theorem recover_at_held_endpoint {E : Type*} [AddCommGroup E] (A B r : E)
    (held : B - A = r) : B = A + r := by
  calc
    B = A + (B - A) := by abel
    _ = A + r := by rw [held]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem relative_velocity {A B : ℝ → E} {s : Set ℝ} {t : ℝ}
    {vA vB : E} (hA : HasDerivWithinAt A vA s t)
    (hB : HasDerivWithinAt B vB s t) :
    HasDerivWithinAt (fun u => B u - A u) (vB - vA) s t :=
  hB.sub hA

/-- Convexity gives a connected time interval. The uniqueness hypothesis excludes
the degenerate singleton argument and supports one-sided derivatives at endpoints. -/
theorem constant_relation_iff_equal_velocities {A B vA vB : ℝ → E} {s : Set ℝ}
    (interval : Convex ℝ s) (unique : UniqueDiffOn ℝ s)
    (hA : ∀ t ∈ s, HasDerivWithinAt A (vA t) s t)
    (hB : ∀ t ∈ s, HasDerivWithinAt B (vB t) s t) :
    (∀ x ∈ s, ∀ y ∈ s, B x - A x = B y - A y) ↔
      (∀ t ∈ s, vB t = vA t) := by
  constructor
  · intro fixed t ht
    have h := relative_velocity (hA t ht) (hB t ht)
    have hz : HasDerivWithinAt (fun u => B u - A u) 0 s t := by
      exact (hasDerivWithinAt_const t s (B t - A t)).congr
        (fun u hu => fixed u hu t ht) rfl
    have he := (h.derivWithin (unique t ht)).symm.trans (hz.derivWithin (unique t ht))
    exact sub_eq_zero.mp he
  · intro equal x hx y hy
    refine interval.is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (f := fun t => B t - A t) ?_ ?_ hx hy
    · exact fun t ht => (relative_velocity (hA t ht) (hB t ht)).differentiableWithinAt
    · intro t ht
      have hz : HasDerivWithinAt (fun u => B u - A u) (0 : E) s t := by
        simpa [equal t ht] using relative_velocity (hA t ht) (hB t ht)
      have hF : HasFDerivWithinAt (fun u => B u - A u)
          (ContinuousLinearMap.toSpanSingleton ℝ (0 : E)) s t := hz.hasFDerivWithinAt
      rw [hF.fderivWithin (unique t ht)]
      ext
      simp

/-- A single observed time has constant position difference on its domain,
although ambient derivatives at that time can differ. -/
theorem singleton_does_not_determine_ambient_velocity :
    ∃ A B : ℝ → ℝ,
      (∀ x ∈ ({0} : Set ℝ), ∀ y ∈ ({0} : Set ℝ), B x - A x = B y - A y) ∧
      HasDerivAt A 0 0 ∧ HasDerivAt B 1 0 := by
  refine ⟨fun _ => 0, fun x => x, ?_, hasDerivAt_const 0 0, hasDerivAt_id 0⟩
  simp

/-- A norm measurement loses orientation, even for a nonzero displacement. -/
theorem distance_does_not_recover_displacement :
    ∃ r s : ℝ, r ≠ s ∧ ‖r‖ = ‖s‖ := by
  exact ⟨1, -1, by norm_num, by simp⟩

end SignalY.PhysicsRelationalKinematics

#print axioms SignalY.PhysicsRelationalKinematics.shared_translation
#print axioms SignalY.PhysicsRelationalKinematics.recover_at_held_endpoint
#print axioms SignalY.PhysicsRelationalKinematics.relative_velocity
#print axioms SignalY.PhysicsRelationalKinematics.constant_relation_iff_equal_velocities
#print axioms SignalY.PhysicsRelationalKinematics.singleton_does_not_determine_ambient_velocity
#print axioms SignalY.PhysicsRelationalKinematics.distance_does_not_recover_displacement
