import SignalY.SetspaceRationalNorm
namespace SignalY.SetspaceRationalComplex
abbrev C := Rat × Rat
def mul (a b : C) : C :=
  (a.1*b.1-a.2*b.2,a.1*b.2+a.2*b.1)
def norm (a : C) : Rat := a.1*a.1+a.2*a.2
def pow (a : C) : Nat → C
  | 0 => (1,0)
  | n+1 => mul (pow a n) a
theorem norm_mul (a b : C) : norm (mul a b) = norm a * norm b := by
  simp only [norm,mul,Rat.sub_eq_add_neg,Rat.mul_add,Rat.add_mul,Rat.neg_mul,Rat.mul_neg]
  simp only [Rat.mul_assoc]
  have hc (x y z : Rat) : x*(y*z)=y*(x*z) := by
    rw [← Rat.mul_assoc,Rat.mul_comm x y,Rat.mul_assoc]
  simp only [hc, Rat.mul_comm]
  grind [Rat.add_assoc,Rat.add_comm,Rat.add_neg_cancel,Rat.add_zero,Rat.zero_add]
theorem norm_pow (a : C) (n : Nat) : norm (pow a n) = norm a ^ n := by
  induction n with
  | zero => simp [pow,norm,Rat.pow_zero,Rat.add_zero]
  | succ n ih => rw [pow,norm_mul,ih,Rat.pow_succ]
theorem square_nonnegative (x : Rat) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  · have hn : 0 ≤ -x := by
      have hh : x < 0 := Classical.not_not.mp (fun hn => h (Rat.not_lt.mp hn))
      exact Rat.le_of_lt (by simpa using Rat.neg_lt_neg hh)
    have hh := Rat.mul_nonneg hn hn
    simpa [Rat.neg_mul,Rat.mul_neg] using hh
theorem nonnegative (a : C) : 0 ≤ norm a := by
  unfold norm
  exact Rat.add_nonneg (square_nonnegative a.1) (square_nonnegative a.2)
theorem root_unit (a : C) (n : Nat) (hn : 0 < n) (h : pow a n = (1,0)) :
    norm a = 1 := by
  have he := norm_pow a n
  rw [h] at he
  have h1 : norm (1,0) = 1 := by simp [norm,Rat.add_zero]
  rw [h1] at he
  exact SignalY.SetspaceRationalNorm.unit_power (norm a) (nonnegative a) n hn he.symm
#print axioms norm_mul
#print axioms norm_pow
#print axioms square_nonnegative
#print axioms nonnegative
#print axioms root_unit
end SignalY.SetspaceRationalComplex
