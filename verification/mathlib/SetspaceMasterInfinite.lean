import SetspaceMasterFiberBundle
import SetspaceTraceComplete
import SetspaceMersenneComplete
namespace SignalY.SetspaceMasterInfinite
open SignalY.SetspaceMasterFiberBundle SignalY.SetspaceMasterTrace
open SignalY.SetspaceFieldFiberBinding SignalY.SetspacePrimeField
open SignalY.SetspaceDivisorCharacter SignalY.SetspaceTraceNorm
noncomputable def term (n : ℕ) (u v : ℝ) (w z : ℂ) : ℂ × ℂ × ℂ :=
  power (n+1) (-w) • (∑ d ∈ depths (n+1), observation (n+1) d u v z)
theorem term_recover (n : ℕ) (u v : ℝ) (w z : ℂ) :
    term n u v w z =
      ((field (n+1) u v : ℂ) * power (n+1) (-w),
       (SignalY.SetspaceMultiplicityTrace.multiplicity (n+1) : ℂ) * power (n+1) (-w),
       character (n+1) (2*z) * power (n+1) (-w)) := by
  unfold term
  rw [fiber_bundle]
  ext <;> simp [smul_eq_mul, mul_comm]
theorem field_summable (u v : ℝ) (hu : -1 ≤ u ∧ u ≤ 1) (w : ℂ)
    (hw : 1 < w.re) :
    Summable (fun n : ℕ => (field (n+1) u v : ℂ) * power (n+1) (-w)) := by
  exact (actual_field_absolute u v hu w hw).of_norm
noncomputable def master (u v : ℝ) (w z : ℂ) : ℂ × ℂ × ℂ :=
  ∑' n : ℕ, term n u v w z
#print axioms term_recover
#print axioms field_summable
end SignalY.SetspaceMasterInfinite
