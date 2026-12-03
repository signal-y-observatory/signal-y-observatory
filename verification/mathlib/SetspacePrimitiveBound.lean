import SetspacePrimitiveMeasurableFull
import Mathlib.Algebra.Order.Ring.Basic
namespace SignalY.SetspacePrimitiveBound
open SignalY.SetspacePrimitiveCard SignalY.SetspacePrimitiveVector
open SignalY.SetspaceFieldGeometry SignalY.SetspaceFieldChannels
open SignalY.SetspacePrimeField SignalY.SetspaceFieldFiberBinding
theorem harmonic_term_bound (n d : ℕ) (i : Fin (count n)) (u v : ℝ) :
    |harmonicTerm n d i u v| ≤ 1 := by
  have hs : (exponentAt n i : ℝ) ≤ ∑ j : Fin (count n), (exponentAt n j : ℝ) :=
    Finset.single_le_sum (fun j _ => Nat.cast_nonneg (exponentAt n j)) (Finset.mem_univ i)
  have hd : 0 < (∑ j : Fin (count n), (exponentAt n j : ℝ)) + 1 := by positivity
  have hq : |(exponentAt n i : ℝ) / ((∑ j : Fin (count n), (exponentAt n j : ℝ))+1)| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hd.le)]
    exact (div_le_one hd).2 (by linarith)
  unfold harmonicTerm
  rw [abs_mul, abs_mul]
  calc
    _ ≤ (1 : ℝ) * 1 * 1 := by
      gcongr
      · exact Real.abs_cos_le_one _
      · exact gaussian_bound _
    _ = 1 := by norm_num
theorem radial_term_bound (n : ℕ) (i : Fin (count n)) (u v : ℝ) :
    |radialTerm n i u v| ≤ 1 := by
  have hd : 0 < (count n : ℝ)+1 := by positivity
  unfold radialTerm
  rw [abs_mul, abs_div, abs_of_pos hd]
  have hq : |gaussian (rho u v)| / ((count n : ℝ)+1) ≤ 1 :=
    (div_le_one hd).2 (by linarith [gaussian_bound (rho u v), Nat.cast_nonneg (α := ℝ) (count n)])
  calc
    _ ≤ (1 : ℝ) * 1 := by gcongr; exact Real.abs_cos_le_one _
    _ = 1 := by norm_num
theorem primitive_bound (n : ℕ) (i : Primitive n) (u v : ℝ) (hu : |u| ≤ 1) :
    |primitive n u v i| ≤ 2 + ((depths n).card : ℝ) := by
  have hc : 0 ≤ ((depths n).card : ℝ) := Nat.cast_nonneg _
  rcases i with d | (di | (j | d))
  · simp only [primitive]
    exact (parity_bound _ _ _ _ _ _ hu).trans (by linarith)
  · rcases di with ⟨d,j⟩
    simp only [primitive]
    exact (harmonic_term_bound n d.val j u v).trans (by linarith)
  · simp only [primitive, abs_mul, abs_of_nonneg hc]
    calc
      _ ≤ ((depths n).card : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left (radial_term_bound n j u v) hc
      _ ≤ _ := by linarith
  · simp only [primitive]
    exact (phase_bound _ _ _).trans (by linarith)
#print axioms harmonic_term_bound
#print axioms radial_term_bound
#print axioms primitive_bound
end SignalY.SetspacePrimitiveBound
