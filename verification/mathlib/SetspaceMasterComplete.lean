import SetspaceMasterInfinite
namespace SignalY.SetspaceMasterComplete
open SignalY.SetspaceMasterInfinite SignalY.SetspaceMasterTrace
open SignalY.SetspaceMasterFiberBundle SignalY.SetspaceTraceSummable
open SignalY.SetspaceTraceRegroup SignalY.SetspaceTraceComplete
open SignalY.SetspaceMultiplicityTrace SignalY.SetspaceDivisorCharacter
theorem multiplicity_absolute (w : ℂ) (hw : 1 < w.re) :
    Summable (fun n : ℕ => ‖(SetspaceMultiplicityTrace.multiplicity (n+1) : ℂ) * power (n+1) (-w)‖) := by
  apply (single_norm w hw).mul_left (2 : ℝ) |>.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro n
  rw [norm_mul, Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have h : SetspaceMultiplicityTrace.multiplicity (n+1) ≤ 2 := by
    classical
    unfold SetspaceMultiplicityTrace.multiplicity
    split <;> omega
  exact_mod_cast h

theorem character_absolute (w z : ℂ) (h : 1 + |z.re| < w.re) :
    Summable (fun n : ℕ => ‖character n (2*z) * power n (-w)‖) := by
  have hs : Summable (fun x : ℕ × ℕ => ‖f w z x‖) := double_norm w z h
  have ht := (hs.hasSum.tsum_fiberwise index).summable
  apply ht.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro n
  rw [← fiber_tsum n w z]
  exact norm_tsum_le_tsum_norm (hs.subtype (fun x => index x = n))

#print axioms multiplicity_absolute
#print axioms character_absolute
theorem master_hasSum (u v : ℝ) (hu : -1 ≤ u ∧ u ≤ 1)
    (w z : ℂ) (h : 1 + |z.re| < w.re) :
    HasSum (fun n : ℕ => term n u v w z)
      ((∑' n : ℕ, (field (n+1) u v : ℂ) * power (n+1) (-w)),
       (∑' n : ℕ, (SetspaceMultiplicityTrace.multiplicity (n+1) : ℂ) * power (n+1) (-w)),
       (∑' n : ℕ, character (n+1) (2*z) * power (n+1) (-w))) := by
  have hw : 1 < w.re := by linarith [abs_nonneg z.re]
  have hf := field_summable u v hu w hw
  have hm := (multiplicity_absolute w hw).of_norm
  have hc := (character_absolute w z h).of_norm
  have hc' : Summable (fun n : ℕ => character (n+1) (2*z) * power (n+1) (-w)) :=
    (summable_nat_add_iff 1).2 hc
  simp_rw [term_recover]
  exact hf.hasSum.prodMk (hm.hasSum.prodMk hc'.hasSum)

theorem master_summable (u v : ℝ) (hu : -1 ≤ u ∧ u ≤ 1)
    (w z : ℂ) (h : 1 + |z.re| < w.re) :
    Summable (fun n : ℕ => term n u v w z) :=
  (master_hasSum u v hu w z h).summable

theorem master_identity (u v : ℝ) (hu : -1 ≤ u ∧ u ≤ 1)
    (w z : ℂ) (h : 1 + |z.re| < w.re) :
    master u v w z =
      ((∑' n : ℕ, (field (n+1) u v : ℂ) * power (n+1) (-w)),
       riemannZeta w + ∑' d : ℕ, power (2^(d+1)-1) (-w),
       riemannZeta (w-z) * riemannZeta (w+z)) := by
  have hw : 1 < w.re := by linarith [abs_nonneg z.re]
  have hc := (character_absolute w z h).of_norm
  have ht := master_trace w z h
  have hzero : character 0 (2*z) * power 0 (-w) = 0 := by simp [character]
  rw [← hc.sum_add_tsum_nat_add 1] at ht
  simp only [Finset.sum_range_one, hzero, zero_add] at ht
  unfold master
  rw [(master_hasSum u v hu w z h).tsum_eq,
      SignalY.SetspaceMersenneComplete.complete_multiplicity w hw, ht]

#print axioms master_hasSum
#print axioms master_summable
#print axioms master_identity
end SignalY.SetspaceMasterComplete