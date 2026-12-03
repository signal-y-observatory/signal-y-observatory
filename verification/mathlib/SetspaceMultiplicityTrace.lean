import SetspaceTraceProduct
namespace SignalY.SetspaceMultiplicityTrace
open SignalY.SetspaceMasterTrace SignalY.SetspaceTraceSummable SignalY.SetspaceTraceProduct
def boundary (n : ℕ) : Prop := ∃ d : ℕ, n = 2^(d+1)-1
noncomputable def multiplicity (n : ℕ) : ℕ := by
  classical
  exact 1 + if boundary n then 1 else 0
noncomputable def correction (s : ℂ) (n : ℕ) : ℂ := by
  classical
  exact if boundary (n+1) then power (n+1) (-s) else 0
theorem coefficient_split (s : ℂ) (n : ℕ) :
    (multiplicity (n+1) : ℂ) * power (n+1) (-s) =
      power (n+1) (-s) + correction s n := by
  classical
  by_cases h : boundary (n+1) <;> simp [multiplicity, correction, h, two_mul]
theorem correction_summable (s : ℂ) (hs : 1 < s.re) :
    Summable (correction s) := by
  classical
  apply Summable.of_norm
  apply (single_norm s hs).of_nonneg_of_le
  · intro n
    exact norm_nonneg _
  · intro n
    by_cases h : boundary (n+1) <;> simp [correction, h]
theorem multiplicity_trace (s : ℂ) (hs : 1 < s.re) :
    (∑' n : ℕ, (multiplicity (n+1) : ℂ) * power (n+1) (-s)) =
      riemannZeta s + ∑' n : ℕ, correction s n := by
  simp_rw [coefficient_split]
  rw [Summable.tsum_add (single_norm s hs).of_norm (correction_summable s hs), single_zeta s hs]
#print axioms coefficient_split
#print axioms correction_summable
#print axioms multiplicity_trace
end SignalY.SetspaceMultiplicityTrace
