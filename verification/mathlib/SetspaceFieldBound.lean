import SetspaceFieldArithmetic
namespace SignalY.SetspaceFieldBound
open SignalY.SetspaceFieldChannels SignalY.SetspaceFieldArithmetic
theorem channel_bundle {k : ℕ} (a p : Fin k → ℕ) (e : Bool)
    (n : ℕ) (u rx r theta mu rho : ℝ) (hu : |u| ≤ 1) :
    |parity e u rx r theta mu + harmonic a p theta mu rho +
      radial a p rho + phase n mu r| < 5 := by
  have h1 := parity_bound e u rx r theta mu hu
  have h2 := harmonic_bound a p theta mu rho
  have h3 := radial_bound a p rho
  have h4 := phase_bound n mu r
  have h5 := abs_add_le (parity e u rx r theta mu) (harmonic a p theta mu rho)
  have h6 := abs_add_le (parity e u rx r theta mu + harmonic a p theta mu rho) (radial a p rho)
  have h7 := abs_add_le (parity e u rx r theta mu + harmonic a p theta mu rho + radial a p rho) (phase n mu r)
  linarith
theorem fiber_bound {ι : Type*} (s : Finset ι) (g : ι → ℝ)
    (hs : s.Nonempty) (hg : ∀ i ∈ s, |g i| < 5) :
    |∑ i ∈ s, g i| < 5 * (s.card : ℝ) := by
  calc
    _ ≤ ∑ i ∈ s, |g i| := Finset.abs_sum_le_sum_abs _ _
    _ < ∑ _i ∈ s, (5 : ℝ) := Finset.sum_lt_sum_of_nonempty hs hg
    _ = _ := by simp [mul_comm]
theorem two_fiber_bound {ι : Type*} (s : Finset ι) (g : ι → ℝ)
    (hs : s.Nonempty) (hc : s.card ≤ 2) (hg : ∀ i ∈ s, |g i| < 5) :
    |∑ i ∈ s, g i| < 10 := by
  have h := fiber_bound s g hs hg
  have hcard : (s.card : ℝ) ≤ 2 := by exact_mod_cast hc
  linarith
#print axioms channel_bundle
#print axioms fiber_bound
#print axioms two_fiber_bound
end SignalY.SetspaceFieldBound
