import SetspaceFieldChannels
namespace SignalY.SetspaceFieldArithmetic
open SignalY.SetspaceFieldChannels
open scoped BigOperators
noncomputable def harmonic {k : ℕ} (a p : Fin k → ℕ) (theta mu rho : ℝ) : ℝ :=
  ∑ i : Fin k, (a i : ℝ) / ((∑ j : Fin k, (a j : ℝ))+1) *
    Real.cos (p i * theta-mu) * gaussian (rho-(i.val+1:ℝ)/(k+1))
noncomputable def radial {k : ℕ} (a p : Fin k → ℕ) (rho : ℝ) : ℝ :=
  gaussian rho / (k+1) * ∑ i : Fin k, Real.cos ((a i+1)*Real.pi*rho+p i)
theorem harmonic_bound {k : ℕ} (a p : Fin k → ℕ) (theta mu rho : ℝ) :
    |harmonic a p theta mu rho| < 1 := by
  let S : ℝ := ∑ j : Fin k, (a j : ℝ)
  have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have hd : 0 < S+1 := by linarith
  unfold harmonic
  calc
    _ ≤ ∑ i : Fin k, |(a i : ℝ)/(S+1)*Real.cos (p i*theta-mu)*gaussian (rho-(i.val+1:ℝ)/(k+1))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin k, (a i : ℝ)/(S+1) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hd.le)]
      have hq : 0 ≤ (a i : ℝ)/(S+1) := div_nonneg (Nat.cast_nonneg _) hd.le
      calc
        _ ≤ ((a i : ℝ)/(S+1)*1)*1 := by
          gcongr
          · exact Real.abs_cos_le_one _
          · exact gaussian_bound _
        _ = _ := by ring
    _ = S/(S+1) := by rw [← Finset.sum_div]
    _ < 1 := (div_lt_one hd).2 (by linarith)
theorem radial_bound {k : ℕ} (a p : Fin k → ℕ) (rho : ℝ) :
    |radial a p rho| < 1 := by
  have hd : 0 < (k:ℝ)+1 := by positivity
  have hs : |∑ i : Fin k, Real.cos ((a i+1)*Real.pi*rho+p i)| ≤ (k:ℝ) := by
    calc
      _ ≤ ∑ i : Fin k, |Real.cos ((a i+1)*Real.pi*rho+p i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin k, (1:ℝ) := Finset.sum_le_sum (fun _ _ => Real.abs_cos_le_one _)
      _ = _ := by simp
  unfold radial
  rw [abs_mul, abs_div, abs_of_pos hd]
  calc
    _ ≤ 1/((k:ℝ)+1)*(k:ℝ) := by
      gcongr
      exact gaussian_bound _
    _ = (k:ℝ)/((k:ℝ)+1) := by ring
    _ < 1 := (div_lt_one hd).2 (by linarith)
#print axioms harmonic_bound
#print axioms radial_bound
end SignalY.SetspaceFieldArithmetic
