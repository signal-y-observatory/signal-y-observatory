import SetspaceDivisorCharacter
namespace SignalY.SetspaceMasterTrace
noncomputable def power (n : ℕ) (s : ℂ) : ℂ :=
  Complex.exp (s * (Real.log (n : ℝ) : ℂ))
theorem power_mul (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) (s : ℂ) :
    power (a*b) s = power a s * power b s := by
  unfold power
  rw [← Complex.exp_add]
  push_cast
  rw [Real.log_mul (by exact_mod_cast ha) (by exact_mod_cast hb)]
  push_cast
  congr 1
  ring
theorem coefficient (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) (w z : ℂ) :
    SetspaceDivisorCharacter.weight (a*b) a (2*z) * power (a*b) (-w) =
      power a (-(w-z)) * power b (-(w+z)) := by
  unfold SetspaceDivisorCharacter.weight power
  rw [← Complex.exp_add, ← Complex.exp_add]
  push_cast
  rw [Real.log_mul (by exact_mod_cast ha) (by exact_mod_cast hb)]
  push_cast
  congr 1
  ring
#print axioms power_mul
#print axioms coefficient
end SignalY.SetspaceMasterTrace
