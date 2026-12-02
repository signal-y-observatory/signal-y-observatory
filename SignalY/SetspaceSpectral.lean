import SignalY.SetspaceGeometric
namespace SignalY.SetspaceSpectral
structure Carrier (R : Type) where
  zero : R
  one : R
  add : R → R → R
  mul : R → R → R
  sub : R → R → R
  zero_mul : ∀ x, mul zero x = zero
  mul_zero : ∀ x, mul x zero = zero
  mul_one : ∀ x, mul x one = x
  assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  distribute : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)
  self_sub : sub one one = zero
  telescope_step : ∀ x q, add (mul (sub x one) q) (sub q one) = sub (mul x q) one
  sub_zero : ∀ x, sub x one = zero → x = one
def power {R : Type} (g : Carrier R) (q : R) : Nat → R
  | 0 => g.one
  | n+1 => g.mul (power g q n) q
def series {R : Type} (g : Carrier R) (q : R) : Nat → R
  | 0 => g.zero
  | n+1 => g.add (g.mul (series g q n) q) g.one
theorem telescope {R : Type} (g : Carrier R) (q : R) (n : Nat) :
    g.mul (g.sub q g.one) (series g q n) = g.sub (power g q n) g.one := by
  induction n with
  | zero => rw [series,power,g.mul_zero,g.self_sub]
  | succ n ih =>
    rw [series,power,g.distribute,← g.assoc,ih,g.mul_one,g.telescope_step]
theorem root_power {R : Type} (g : Carrier R) (q : R) (n : Nat)
    (h : series g q n = g.zero) : power g q n = g.one := by
  have ht := telescope g q n
  rw [h,g.mul_zero] at ht
  exact g.sub_zero _ ht.symm
theorem norm_transfer {R S : Type} (g : Carrier R) (q : R) (n : Nat)
    (norm : R → S) (unit : S)
    (norm_one : norm g.one = unit)
    (detect : 0 < n → norm (power g q n) = unit → norm q = unit)
    (hn : 0 < n) (h : series g q n = g.zero) : norm q = unit := by
  apply detect hn
  rw [root_power g q n h,norm_one]
#print axioms telescope
#print axioms root_power
#print axioms norm_transfer
end SignalY.SetspaceSpectral
