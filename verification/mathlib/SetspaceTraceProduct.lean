import SetspaceTraceSummable
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.NumberTheory.LSeries.RiemannZeta
namespace SignalY.SetspaceTraceProduct
open SignalY.SetspaceMasterTrace SignalY.SetspaceTraceSummable
theorem product_sum (w z : ℂ) (h : 1 + |z.re| < w.re) :
    (∑' x : ℕ × ℕ, power (x.1+1) (-(w-z)) * power (x.2+1) (-(w+z))) =
    (∑' a : ℕ, power (a+1) (-(w-z))) *
    (∑' b : ℕ, power (b+1) (-(w+z))) := by
  obtain ⟨hm,hp⟩ := SetspaceTraceNorm.convergence_region w z h
  exact (tsum_mul_tsum_of_summable_norm (single_norm (w-z) hm) (single_norm (w+z) hp)).symm
theorem positive_power (n : ℕ) (s : ℂ) :
    power (n+1) (-s) = 1 / ((n+1 : ℕ) : ℂ)^s := by
  have hn : (((n+1 : ℕ) : ℂ)) ≠ 0 := by
    exact_mod_cast (Nat.succ_ne_zero n)
  unfold power
  rw [one_div, ← Complex.cpow_neg, Complex.cpow_def_of_ne_zero hn]
  have hr : (0 : ℝ) ≤ ((n+1 : ℕ) : ℝ) := by positivity
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_log hr]
  congr 1
  ring
theorem single_zeta (s : ℂ) (hs : 1 < s.re) :
    (∑' n : ℕ, power (n+1) (-s)) = riemannZeta s := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
  apply tsum_congr
  intro n
  simpa only [Nat.cast_add, Nat.cast_one] using positive_power n s
theorem product_zeta (w z : ℂ) (h : 1 + |z.re| < w.re) :
    (∑' x : ℕ × ℕ, power (x.1+1) (-(w-z)) * power (x.2+1) (-(w+z))) =
      riemannZeta (w-z) * riemannZeta (w+z) := by
  obtain ⟨hm,hp⟩ := SetspaceTraceNorm.convergence_region w z h
  rw [product_sum w z h, single_zeta _ hm, single_zeta _ hp]
#print axioms product_sum
#print axioms positive_power
#print axioms single_zeta
#print axioms product_zeta
end SignalY.SetspaceTraceProduct
