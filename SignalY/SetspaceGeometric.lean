import SignalY.SetspaceCentered
namespace SignalY.SetspaceGeometric
def geometric (q : Int) : Nat → Int
  | 0 => 0
  | n+1 => geometric q n * q + 1
theorem telescoping (q : Int) (n : Nat) :
    (q-1)*geometric q n = q^n-1 := by
  induction n with
  | zero => simp [geometric]
  | succ n ih =>
    rw [geometric, Int.pow_succ, Int.mul_add, ← Int.mul_assoc, ih]
    rw [Int.sub_mul]
    omega
theorem root_power (q : Int) (n : Nat) (h : geometric q n = 0) :
    q^n = 1 := by
  have ht := telescoping q n
  rw [h, Int.mul_zero] at ht
  omega
theorem at_one (n : Nat) : geometric 1 n = (n : Int) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [geometric,ih]
theorem one_not_root (n : Nat) (h : 0 < n) : geometric 1 n ≠ 0 := by
  rw [at_one]
  omega
theorem affine_phase (A a : Nat) (h : a ≤ A) :
    SignalY.SetspaceCentered.center A (A-a) =
      -SignalY.SetspaceCentered.center A a :=
  SignalY.SetspaceCentered.reflection A a h
#print axioms telescoping
#print axioms root_power
#print axioms at_one
#print axioms one_not_root
#print axioms affine_phase
end SignalY.SetspaceGeometric
