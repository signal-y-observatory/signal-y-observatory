import SetspaceFieldFiberBinding
import SetspaceFieldSummable
namespace SignalY.SetspaceFieldCanonical
open SignalY.SetspaceFieldFiberBinding SignalY.SetspaceFieldBound SignalY.SetspaceFieldSummable SignalY.SetspaceMasterTrace
theorem canonical_card_le (n : ℕ) : (depths n).card ≤ 2 := by
  rw [exact_card]
  classical
  unfold SetspaceMultiplicityTrace.multiplicity
  split <;> omega
theorem canonical_field_bound (n : ℕ) (g : ℕ → ℝ)
    (hg : ∀ d ∈ depths n, |g d| < 5) :
    |∑ d ∈ depths n, g d| < 10 :=
  two_fiber_bound (depths n) g (depths_nonempty n) (canonical_card_le n) hg
theorem canonical_field_absolute (g : ℕ → ℕ → ℝ) (s : ℂ)
    (hs : 1 < s.re) (hg : ∀ n d, d ∈ depths n → |g n d| < 5) :
    Summable (fun n : ℕ => ‖((∑ d ∈ depths (n+1), g (n+1) d : ℝ) : ℂ) * power (n+1) (-s)‖) := by
  apply field_absolute _ s hs
  intro n
  exact (canonical_field_bound (n+1) (g (n+1)) (hg (n+1))).le
#print axioms canonical_card_le
#print axioms canonical_field_bound
#print axioms canonical_field_absolute
end SignalY.SetspaceFieldCanonical
