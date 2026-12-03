import SetspaceFieldCanonical
import SetspaceFieldArithmetic
namespace SignalY.SetspaceFieldGeometry
open SignalY.SetspaceFieldFiberBinding SignalY.SetspaceFieldCanonical
open SignalY.SetspaceFieldChannels SignalY.SetspaceFieldArithmetic SignalY.SetspaceFieldBound
open SignalY.SetspaceMasterTrace
noncomputable def mu (n d : ℕ) : ℝ := (n : ℝ) + d
noncomputable def mean (n : ℕ) : ℝ :=
  (∑ d ∈ depths n, mu n d) / (depths n).card
noncomputable def rho (u v : ℝ) : ℝ := Real.sqrt (u^2+v^2)
noncomputable def rhoX (n d : ℕ) (u v : ℝ) : ℝ :=
  Real.sqrt (u^2+(v-(mu n d-mean n))^2)
noncomputable def angle (u v : ℝ) : ℝ := Complex.arg (u + v * Complex.I)
noncomputable def channel {k : ℕ} (a p : Fin k → ℕ) (n d : ℕ) (u v : ℝ) : ℝ :=
  parity (n % 2 == 0) u (rhoX n d u v) (rho u v) (angle u v) (mu n d) +
  harmonic a p (angle u v) (mu n d) (rho u v) +
  radial a p (rho u v) + phase n (mu n d) (rho u v)
theorem geometry_bound {k : ℕ} (a p : Fin k → ℕ) (n d : ℕ) (u v : ℝ)
    (hu : -1 ≤ u ∧ u ≤ 1) : |channel a p n d u v| < 5 := by
  exact channel_bundle a p (n % 2 == 0) n u (rhoX n d u v)
    (rho u v) (angle u v) (mu n d) (rho u v) (abs_le.mpr hu)
theorem geometry_field_absolute (k : ℕ → ℕ) (a p : (n : ℕ) → Fin (k n) → ℕ)
    (u v : ℝ) (hu : -1 ≤ u ∧ u ≤ 1) (s : ℂ) (hs : 1 < s.re) :
    Summable (fun n : ℕ => ‖((∑ d ∈ depths (n+1), channel (a (n+1)) (p (n+1)) (n+1) d u v : ℝ) : ℂ) * power (n+1) (-s)‖) := by
  apply canonical_field_absolute (fun n d => channel (a n) (p n) n d u v) s hs
  intro n d _
  exact geometry_bound (a n) (p n) n d u v hu
#print axioms geometry_bound
#print axioms geometry_field_absolute
end SignalY.SetspaceFieldGeometry
