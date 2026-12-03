import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
namespace SignalY.SetspaceComplex
def geometric (q : ℂ) : ℕ → ℂ
  | 0 => 0
  | n+1 => geometric q n * q + 1
theorem telescope (q : ℂ) (n : ℕ) :
    (q-1)*geometric q n = q^n-1 := by
  induction n with
  | zero => simp [geometric]
  | succ n ih =>
    rw [geometric, pow_succ, mul_add, ← mul_assoc, ih, mul_one]
    ring
theorem root_power (q : ℂ) (n : ℕ) (h : geometric q n = 0) : q^n = 1 := by
  have ht := telescope q n
  rw [h, mul_zero] at ht
  exact sub_eq_zero.mp ht.symm
theorem root_norm (q : ℂ) (n : ℕ) (hn : 0 < n) (h : geometric q n = 0) :
    ‖q‖ = 1 := by
  have hp := congrArg (fun x : ℂ => ‖x‖) (root_power q n h)
  rw [norm_pow, norm_one] at hp
  have h0 := norm_nonneg q
  by_contra he
  rcases lt_or_gt_of_ne he with hl | hg
  · have hh := pow_lt_one₀ h0 hl (Nat.ne_of_gt hn)
    linarith
  · have hh := one_lt_pow₀ hg (Nat.ne_of_gt hn)
    linarith
noncomputable def character (p : ℝ) (A : ℕ) (z : ℂ) : ℂ :=
  Complex.exp (-((A : ℂ) * z * (Real.log p : ℂ)) / 2) *
    geometric (Complex.exp (z * (Real.log p : ℂ))) (A+1)
theorem character_zero (p : ℝ) (hp : 1 < p) (A : ℕ) (z : ℂ)
    (h : character p A z = 0) : z.re = 0 := by
  have hg : geometric (Complex.exp (z * (Real.log p : ℂ))) (A+1) = 0 := by
    exact (mul_eq_zero.mp h).resolve_left (Complex.exp_ne_zero _)
  have hn := root_norm _ (A+1) (Nat.succ_pos _) hg
  rw [Complex.norm_exp, ← Real.exp_zero] at hn
  have he := Real.exp_injective hn
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at he
  exact (mul_eq_zero.mp he).resolve_right (ne_of_gt (Real.log_pos hp))
#print axioms telescope
#print axioms root_power
#print axioms root_norm
#print axioms character_zero
end SignalY.SetspaceComplex
