import Std

/-!
Section 7.333 arithmetic: keep both ordered return coefficients, then
project to the row modulus. The arithmetic lemmas are universal in the
exponents and use less than primality (only a nonzero integral base).
-/
namespace SignalY.SecondCenterCoefficients

theorem cancel_common_factor (a b c : Int) (ha : a ≠ 0)
    (h : a*b ∣ a*c) : b ∣ c := by
  obtain ⟨z,hz⟩ := h
  exact ⟨z, Int.eq_of_mul_eq_mul_left ha (by simpa [Int.mul_assoc] using hz)⟩

theorem power_factor_threshold (p c : Int) (hp : p ≠ 0) (a b : Nat) :
    p^a ∣ c * p^b ↔ p^(a-b) ∣ c := by
  by_cases hab : a ≤ b
  · rw [Nat.sub_eq_zero_of_le hab, Int.pow_zero]
    refine ⟨fun _ => ⟨c, by simp⟩, fun _ => ?_⟩
    refine ⟨c*p^(b-a), ?_⟩
    have he : b = a+(b-a) := by omega
    have hb : p^b = p^a * p^(b-a) := by
      exact (congrArg (fun i : Nat => p^i) he).trans (Int.pow_add _ _ _)
    rw [hb]
    ac_rfl
  · have he : a = b+(a-b) := by omega
    have ha : p^a = p^b * p^(a-b) := by
      exact (congrArg (fun i : Nat => p^i) he).trans (Int.pow_add _ _ _)
    rw [ha, Int.mul_comm c (p^b)]
    constructor
    · exact cancel_common_factor _ _ _ (Int.pow_ne_zero hp)
    · rintro ⟨z,hz⟩
      exact ⟨z, by rw [hz, Int.mul_assoc]⟩

/-- Testing the order-p generator at a source of exponent aj gives
exactly the destination-row invisibility threshold. -/
theorem invisible_coefficient_threshold (p c : Int) (hp : p ≠ 0)
    (ai aj : Nat) (hj : 0 < aj) :
    p^ai ∣ c * p^(aj-1) ↔ p^(ai+1-aj) ∣ c := by
  have he : ai-(aj-1) = ai+1-aj := by omega
  rw [power_factor_threshold p c hp, he]

/-- A row coefficient annihilating the order-p generator also
annihilates a change by the whole source modulus. Consequently using
different source and destination representatives preserves the product
at the destination modulus. -/
theorem invisible_product_well_defined (p c x u v : Int) (ai aj : Nat)
    (hj : 0 < aj) (hc : p^ai ∣ c*p^(aj-1)) :
    p^ai ∣ (c+p^ai*u)*(x+p^aj*v)-c*x := by
  obtain ⟨z,hz⟩ := hc
  have he : aj = (aj-1)+1 := by omega
  have hq : p^aj = p^(aj-1)*p := by
    exact (congrArg (fun n : Nat => p^n) he).trans (Int.pow_succ _ _)
  refine ⟨z*p*v + u*(x+p^aj*v), ?_⟩
  have hz' : c*p^aj = p^ai*(z*p) := by
    rw [hq, ← Int.mul_assoc, hz, Int.mul_assoc]
  calc
    _ = c*p^aj*v+p^ai*u*(x+p^aj*v) := by grind
    _ = _ := by rw [hz']; grind

/-- Cancels a multiplier of the form 1 + p*t at every p-power precision. -/
theorem cancel_one_add_mul (p : Int) (hp : p ≠ 0) (n : Nat) (s t : Int)
    (h : p^n ∣ s*(1+p*t)) : p^n ∣ s := by
  induction n generalizing s with
  | zero => exact ⟨s, by simp⟩
  | succ n ih =>
    obtain ⟨z,hz⟩ := h
    rw [Int.pow_succ] at hz
    have hs : s = p*(p^n*z-s*t) := by grind
    obtain ⟨u,hu⟩ : p ∣ s := ⟨_,hs⟩
    have hc : p * p^n ∣ p * (u*(1+p*t)) := by
      refine ⟨z, ?_⟩
      rw [hu] at hz
      simpa [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc] using hz
    obtain ⟨v,hv⟩ := ih u (cancel_common_factor _ _ _ hp hc)
    refine ⟨v, ?_⟩
    rw [hu,hv,Int.pow_succ]
    ac_rfl

/-- The maximal diagonal equality in §7.333(9); no assumptions about
odd primes, division by two, or a chosen matrix representative. -/
theorem maximal_diagonal_scalar_zero (p : Int) (hp : p ≠ 0) (n : Nat)
    (s t d h : Int) (he : d = s*(1+p*t) + h)
    (hd : p^n ∣ d) (hh : p^n ∣ h) : p^n ∣ s := by
  apply cancel_one_add_mul p hp n s t
  have he' : s*(1+p*t) = d-h := by omega
  rw [he']
  exact Int.dvd_sub hd hh

/-- A return coefficient killed by p is terminal at row precision a+1. -/
theorem return_terminal (p d : Int) (hp : p ≠ 0) (a : Nat) :
    p^(a+1) ∣ p*d ↔ p^a ∣ d := by
  simpa [Int.pow_one, Int.mul_comm d p] using power_factor_threshold p d hp (a+1) 1

/-- Paired returns at the two destination rows need not have the same
precision. Keep both witnesses; scalar elimination consumes only the
maximal row needed by the application. -/
theorem paired_returns_terminal (p x y : Int) (hp : p ≠ 0) (a b : Nat)
    (hx : p^(a+1) ∣ p*x) (hy : p^(b+1) ∣ p*y) :
    p^a ∣ x ∧ p^b ∣ y :=
  ⟨(return_terminal p x hp a).mp hx, (return_terminal p y hp b).mp hy⟩

theorem return_test_scalar_zero (p : Int) (hp : p ≠ 0) (a : Nat)
    (s t d h : Int) (he : d = s*(1+p*t) + h)
    (hd : p^(a+1) ∣ p*d) (hh : p^a ∣ h) : p^a ∣ s :=
  maximal_diagonal_scalar_zero p hp a s t d h he
    ((return_terminal p d hp a).mp hd) hh

#print axioms invisible_coefficient_threshold
#print axioms invisible_product_well_defined
#print axioms cancel_one_add_mul
#print axioms maximal_diagonal_scalar_zero
#print axioms paired_returns_terminal
#print axioms return_test_scalar_zero
end SignalY.SecondCenterCoefficients
