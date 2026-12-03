import SetspaceGramCompleteEnergy
namespace SignalY.SetspaceMasterFiberBundle
open SignalY.SetspaceFieldFiberBinding SignalY.SetspacePrimeField
open SignalY.SetspaceMultiplicityTrace SignalY.SetspaceDivisorCharacter
noncomputable def field (n : ℕ) (u v : ℝ) : ℝ :=
  ∑ d ∈ depths n, actualChannel n d u v
noncomputable def observation (n d : ℕ) (u v : ℝ) (z : ℂ) : ℂ × ℂ × ℂ :=
  (actualChannel n d u v, 1, character n (2*z) / (SetspaceMultiplicityTrace.multiplicity n : ℂ))
theorem multiplicity_pos (n : ℕ) : 0 < SetspaceMultiplicityTrace.multiplicity n := by
  classical
  unfold SetspaceMultiplicityTrace.multiplicity
  split <;> omega
theorem fiber_character (n : ℕ) (z : ℂ) :
    (∑ d ∈ depths n, character n (2*z) / (SetspaceMultiplicityTrace.multiplicity n : ℂ)) =
      character n (2*z) := by
  rw [Finset.sum_const, nsmul_eq_mul, exact_card]
  have h : (SetspaceMultiplicityTrace.multiplicity n : ℂ) ≠ 0 := by
    exact_mod_cast (multiplicity_pos n).ne'
  field_simp
theorem fiber_bundle (n : ℕ) (u v : ℝ) (z : ℂ) :
    (∑ d ∈ depths n, observation n d u v z) =
      ((field n u v : ℂ), (SetspaceMultiplicityTrace.multiplicity n : ℂ), character n (2*z)) := by
  apply Prod.ext
  · simp [Prod.fst_sum, observation, field]
  · apply Prod.ext
    · simp [observation, Prod.snd_sum, Prod.fst_sum, exact_card]
    · simp only [Prod.snd_sum, observation]
      exact fiber_character n z
#print axioms multiplicity_pos
#print axioms fiber_character
#print axioms fiber_bundle
end SignalY.SetspaceMasterFiberBundle
