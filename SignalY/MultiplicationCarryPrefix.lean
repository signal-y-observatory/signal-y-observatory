import Std

namespace SignalY.MultiplicationCarryPrefix

/-- Read the originating coefficients in their retained low-to-high order. -/
def weightedPrefix (p : Nat) (coeff : Nat → Nat) : Nat → Nat
  | 0 => 0
  | h+1 => weightedPrefix p coeff h + p^h * coeff h

def carry (p : Nat) (coeff : Nat → Nat) : Nat → Nat
  | 0 => 0
  | h+1 => (coeff h + carry p coeff h) / p

def digit (p : Nat) (coeff : Nat → Nat) (h : Nat) : Nat :=
  (coeff h + carry p coeff h) % p

/-- Section 7.319.1 (1), for every finite prefix of the retained coefficient
stream, not only an entire machine word. -/
theorem multiplication_carry_prefix (p : Nat) (coeff : Nat → Nat) (h : Nat) :
    weightedPrefix p coeff h = weightedPrefix p (digit p coeff) h + p^h * carry p coeff h := by
  induction h with
  | zero => simp [weightedPrefix, carry]
  | succ h ih =>
    have hs := congrArg (fun t : Nat => p^h * t)
      (Nat.mod_add_div (coeff h + carry p coeff h) p)
    simp only [Nat.mul_add] at hs
    change p^h * digit p coeff h + p^h * (p * carry p coeff (h+1)) =
      p^h * coeff h + p^h * carry p coeff h at hs
    rw [← Nat.mul_assoc, ← Nat.pow_succ] at hs
    change p^h * digit p coeff h + p^(h+1) * carry p coeff (h+1) =
      p^h * coeff h + p^h * carry p coeff h at hs
    simp only [weightedPrefix,ih]
    omega

/-- An admitted radix prefix is below its next positional modulus. -/
theorem normalized_prefix_lt (p : Nat) (hp : 0 < p) (coeff : Nat → Nat) (h : Nat) :
    weightedPrefix p (digit p coeff) h < p^h := by
  induction h with
  | zero => simp [weightedPrefix]
  | succ h ih =>
    have hDigit : digit p coeff h < p := Nat.mod_lt _ hp
    have hs : digit p coeff h + 1 ≤ p := by omega
    have hMul := Nat.mul_le_mul_left (p^h) hs
    rw [Nat.mul_add,Nat.mul_one,← Nat.pow_succ] at hMul
    change p^h * digit p coeff h + p^h ≤ p^(h+1) at hMul
    change weightedPrefix p (digit p coeff) h + p^h * digit p coeff h < p^(h+1)
    omega

theorem normalized_prefix_is_remainder (p : Nat) (hp : 0 < p) (coeff : Nat → Nat) (h : Nat) :
    weightedPrefix p coeff h % p^h = weightedPrefix p (digit p coeff) h := by
  rw [multiplication_carry_prefix p coeff h]
  simp [Nat.add_mod,Nat.mod_eq_of_lt (normalized_prefix_lt p hp coeff h)]

/-- Polynomial evaluation of an exact little-endian carrier. -/
def eval (p : Nat) : List Nat → Nat
  | [] => 0
  | a::as => a + p * eval p as

def addCoeffs : List Nat → List Nat → List Nat
  | [], ys => ys
  | xs, [] => xs
  | a::as, b::bs => (a+b)::addCoeffs as bs

/-- Exact coefficient multiplication before any positional digit normalization.
The recursive shift adds one place, not a discarded carry. -/
def convolution : List Nat → List Nat → List Nat
  | [], _ => []
  | a::as, ys => addCoeffs (ys.map (a * ·)) (0::convolution as ys)

theorem eval_addCoeffs (p : Nat) (xs ys : List Nat) :
    eval p (addCoeffs xs ys) = eval p xs + eval p ys := by
  induction xs generalizing ys with
  | nil => simp [addCoeffs,eval]
  | cons a xs ih =>
    cases ys with
    | nil => simp [addCoeffs,eval]
    | cons b ys => simp only [addCoeffs,eval,ih,Nat.mul_add]; omega

theorem eval_scale (p a : Nat) (xs : List Nat) :
    eval p (xs.map (a * ·)) = a * eval p xs := by
  induction xs with
  | nil => simp [eval]
  | cons b xs ih =>
    simp only [List.map_cons,eval,ih,Nat.mul_add]
    ac_rfl

theorem eval_convolution (p : Nat) (xs ys : List Nat) :
    eval p (convolution xs ys) = eval p xs * eval p ys := by
  induction xs with
  | nil => simp [eval,convolution]
  | cons a xs ih =>
    simp only [convolution,eval_addCoeffs,eval_scale,eval,ih,Nat.zero_add,Nat.add_mul,Nat.mul_assoc]

/-- Evaluating the zero-extended raw coefficient stream, then normalizing
its first h digits, gives exactly the product residue at that precision. -/
theorem eval_take_prefix (p : Nat) (xs : List Nat) (h : Nat) :
    weightedPrefix p (fun i => xs[i]?.getD 0) h = eval p (xs.take h) := by
  induction h generalizing xs with
  | zero => simp [weightedPrefix,eval]
  | succ h ih =>
    cases xs with
    | nil =>
      simp only [weightedPrefix,List.getElem?_nil,Option.getD_none,Nat.mul_zero,Nat.add_zero]
      simpa using ih []
    | cons a xs =>
      have shift (f : Nat → Nat) (k : Nat) :
          weightedPrefix p f (k+1) = f 0 + p * weightedPrefix p (fun i => f (i+1)) k := by
        induction k with
        | zero => simp [weightedPrefix]
        | succ k hi =>
          change weightedPrefix p f (k+1) + p^(k+1)*f (k+1) =
            f 0 + p*(weightedPrefix p (fun i => f (i+1)) k + p^k*f (k+1))
          rw [hi,Nat.mul_add,Nat.pow_succ]
          ac_rfl
      rw [shift]
      simp [ih,eval]

theorem eval_low_congruence (p : Nat) (xs : List Nat) (h : Nat) :
    eval p xs % p^h = eval p (xs.take h) % p^h := by
  induction h generalizing xs with
  | zero => simp [Nat.mod_one]
  | succ h ih =>
    cases xs with
    | nil => simp
    | cons a xs =>
      have hD := ih xs
      -- Same lower word gives the same residue after one positional shift.
      rw [List.take_succ_cons,eval,eval,Nat.pow_succ,Nat.mul_comm (p^h) p]
      rw [Nat.add_mod,Nat.add_mod a (p * eval p (xs.take h))]
      rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, hD]

theorem convolution_low_digits (p : Nat) (hp : 0 < p) (xs ys : List Nat) (h : Nat) :
    (eval p xs * eval p ys) % p^h =
      weightedPrefix p (digit p (fun i => (convolution xs ys)[i]?.getD 0)) h := by
  rw [← eval_convolution, eval_low_congruence, ← eval_take_prefix]
  exact normalized_prefix_is_remainder p hp _ h

private theorem length_addCoeffs (xs ys : List Nat) :
    (addCoeffs xs ys).length ≤ max xs.length ys.length := by
  induction xs generalizing ys with
  | nil => simp [addCoeffs]
  | cons a xs ih =>
    cases ys with
    | nil => simp [addCoeffs]
    | cons b ys => simp only [addCoeffs,List.length_cons]; have h := ih ys; omega

private theorem length_convolution (xs ys : List Nat) :
    (convolution xs ys).length ≤ xs.length + ys.length := by
  induction xs with
  | nil => simp [convolution]
  | cons a xs ih =>
    have h := length_addCoeffs (ys.map (a * ·)) (0::convolution xs ys)
    simp only [List.length_map,List.length_cons] at h
    change (addCoeffs (ys.map (a * ·)) (0::convolution xs ys)).length ≤ xs.length+1+ys.length
    omega

private theorem radix_word_bound (p : Nat) (xs : List Nat)
    (hd : ∀ a ∈ xs, a < p) : eval p xs < p^xs.length := by
  induction xs with
  | nil => simp [eval]
  | cons a xs ih =>
    have ha := hd a (by simp)
    have hxs := ih (fun b hb => hd b (by simp [hb]))
    have hmul := Nat.mul_le_mul_left p (show eval p xs+1 ≤ p^xs.length by omega)
    rw [Nat.mul_add,Nat.mul_one] at hmul
    change a + p * eval p xs < p^(xs.length+1)
    rw [Nat.pow_succ,Nat.mul_comm (p^xs.length) p]
    omega

/-- At the full combined digit width, there is no omitted convolution term
and the terminal carry vanishes for admitted input digits. -/
theorem convolution_terminal_carry (p : Nat) (xs ys : List Nat)
    (hx : ∀ a ∈ xs, a < p) (hy : ∀ a ∈ ys, a < p) :
    carry p (fun i => (convolution xs ys)[i]?.getD 0) (xs.length+ys.length) = 0 := by
  let h := xs.length+ys.length
  let u := fun (i : Nat) => (convolution xs ys)[i]?.getD 0
  have hl : (convolution xs ys).length ≤ h := length_convolution xs ys
  have hpref : weightedPrefix p u h = eval p xs * eval p ys := by
    rw [show weightedPrefix p u h = eval p ((convolution xs ys).take h) by exact eval_take_prefix p _ _,
      List.take_of_length_le hl,eval_convolution]
  have hx' := radix_word_bound p xs hx
  have hy' := radix_word_bound p ys hy
  have hbound : eval p xs * eval p ys < p^h := by
    rw [show p^h = p^xs.length * p^ys.length from Nat.pow_add ..]
    exact Nat.mul_lt_mul_of_lt_of_le hx' (Nat.le_of_lt hy') (by omega)
  have he := multiplication_carry_prefix p u h
  rw [hpref] at he
  change carry p u h = 0
  by_cases hz : carry p u h = 0
  · exact hz
  · have hh := Nat.mul_le_mul_left (p^h) (show 1 ≤ carry p u h by omega)
    rw [Nat.mul_one] at hh
    omega

#print axioms multiplication_carry_prefix
#print axioms convolution_low_digits
#print axioms convolution_terminal_carry
end SignalY.MultiplicationCarryPrefix
