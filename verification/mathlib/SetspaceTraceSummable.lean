import SetspaceTraceNorm
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.Real
namespace SignalY.SetspaceTraceSummable
open SignalY.SetspaceMasterTrace
theorem single_norm (s : ℂ) (hs : 1 < s.re) :
    Summable (fun n : ℕ => ‖power (n+1) (-s)‖) := by
  have h := Real.summable_nat_rpow.mpr (show -s.re < -1 by linarith)
  have hh := (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ)^(-s.re)) 1).2 h
  apply hh.congr
  intro n
  rw [SetspaceTraceNorm.power_norm, Complex.neg_re, Real.rpow_def_of_pos (by positivity : 0 < ((n+1 : ℕ) : ℝ))]
  ring_nf
theorem double_norm (w z : ℂ) (h : 1 + |z.re| < w.re) :
    Summable (fun x : ℕ × ℕ => ‖power (x.1+1) (-(w-z)) * power (x.2+1) (-(w+z))‖) := by
  obtain ⟨hm,hp⟩ := SetspaceTraceNorm.convergence_region w z h
  have hf := single_norm (w-z) hm
  have hg := single_norm (w+z) hp
  simp only [norm_mul]
  apply (summable_prod_of_nonneg (fun x => mul_nonneg (norm_nonneg _) (norm_nonneg _))).2
  constructor
  · intro x
    exact hg.mul_left (norm (power (x+1) (-(w-z))))
  · simp_rw [hg.tsum_mul_left]
    exact hf.mul_right _
#print axioms single_norm
#print axioms double_norm
end SignalY.SetspaceTraceSummable
