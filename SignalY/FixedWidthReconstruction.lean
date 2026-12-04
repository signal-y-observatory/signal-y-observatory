import Std

/-! §7.320.5: exact integer witnesses, signed range bounds, and independently
checkable rational reconstruction. The checker here uses unbounded integers. -/
namespace SignalY.FixedWidthReconstruction

def TermsBound (A B : Nat) (xs : List (Int × Int)) : Prop :=
  ∀ x ∈ xs, x.1.natAbs ≤ A ∧ x.2.natAbs ≤ B

def dot : List (Int × Int) → Int
  | [] => 0
  | x :: xs => x.1 * x.2 + dot xs

def accumulate (acc : Int) (xs : List (Int × Int)) : Int :=
  xs.foldl (fun acc x => acc + x.1 * x.2) acc

theorem accumulate_exact (acc : Int) (xs : List (Int × Int)) :
    accumulate acc xs = acc + dot xs := by
  induction xs generalizing acc with
  | nil => simp [accumulate, dot]
  | cons x xs ih =>
    change accumulate (acc + x.1*x.2) xs = acc + (x.1*x.2 + dot xs)
    rw [ih, Int.add_assoc]

private theorem term_bound {A B : Nat} {x : Int × Int}
    (h : x.1.natAbs ≤ A ∧ x.2.natAbs ≤ B) :
    (x.1*x.2).natAbs ≤ A*B := by
  rw [Int.natAbs_mul]
  exact Nat.mul_le_mul h.1 h.2

theorem dot_bound {A B : Nat} {xs : List (Int × Int)} (h : TermsBound A B xs) :
    (dot xs).natAbs ≤ xs.length * (A*B) := by
  induction xs with
  | nil => simp [dot]
  | cons x xs ih =>
    have hx := term_bound (h x (by simp))
    have ht := ih (fun y hy => h y (by simp [hy]))
    calc
      _ ≤ (x.1*x.2).natAbs + (dot xs).natAbs := Int.natAbs_add_le _ _
      _ ≤ A*B + xs.length*(A*B) := Nat.add_le_add hx ht
      _ = _ := by simp [Nat.succ_mul, Nat.add_comm]

/-- With k bits above the sign, the signed interval includes its negative endpoint. -/
def InSignedRange (k : Nat) (x : Int) : Prop :=
  -(2^(k) : Int) ≤ x ∧ x < (2^k : Int)

theorem symmetric_fit {k : Nat} {x : Int} (h : x.natAbs ≤ 2^k-1) :
    InSignedRange k x := by
  have hp : 0 < (2^k : Nat) := Nat.pow_pos (by decide)
  have ha : x ≤ (x.natAbs : Int) := Int.le_natAbs
  have hn : -x ≤ (x.natAbs : Int) := by simpa using (Int.le_natAbs (a := -x))
  have hc : ((2^k : Nat) : Int) = 2^k := by simp
  unfold InSignedRange
  omega

theorem signed_dot_safety {k A B : Nat} {xs : List (Int × Int)}
    (h : TermsBound A B xs) (width : xs.length * (A*B) ≤ 2^k-1) :
    (∀ x ∈ xs, InSignedRange k (x.1*x.2)) ∧
    (∀ n, InSignedRange k (accumulate 0 (xs.take n))) := by
  constructor
  · intro x hx
    apply symmetric_fit
    have hlen : 1 ≤ xs.length := List.length_pos_of_mem hx
    exact Nat.le_trans (term_bound (h x hx))
      (Nat.le_trans (by simpa using Nat.mul_le_mul_right (A*B) hlen) width)
  · intro n
    rw [accumulate_exact, Int.zero_add]
    apply symmetric_fit
    have hb := dot_bound (A:=A) (B:=B) (xs:=xs.take n)
      (fun x hx => h x (List.mem_of_mem_take hx))
    exact Nat.le_trans hb (Nat.le_trans (Nat.mul_le_mul_right _ (List.length_take_le' n xs)) width)

theorem bound_attained (n A B : Nat) :
    dot (List.replicate n ((A : Int),(B : Int))) = (n : Int)*((A : Int)*(B : Int)) := by
  induction n with
  | zero => simp [dot]
  | succ n ih =>
    rw [List.replicate_succ, dot, ih, Int.natCast_succ, Int.add_mul, Int.one_mul, Int.add_comm]

/-- An i64 subtraction-of-product fits in signed i128, including MIN inputs. -/
theorem widened_sub_product {a b r : Int}
    (ha : a.natAbs ≤ 2^63) (hb : b.natAbs ≤ 2^63) (hr : r.natAbs ≤ 2^63) :
    InSignedRange 127 (r*b) ∧ InSignedRange 127 (a-r*b) := by
  have hm : (r*b).natAbs ≤ 2^63 * 2^63 := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul hr hb
  exact ⟨symmetric_fit (Nat.le_trans hm (by decide)),
    symmetric_fit (Nat.le_trans (Int.natAbs_sub_le _ _)
      (Nat.le_trans (Nat.add_le_add ha hm) (by decide)))⟩

/-- A u64 modulus times an i64 witness fits in signed i128, including MIN. -/
theorem widened_modulus_product {q : Nat} {k : Int}
    (hq : q ≤ 2^64-1) (hk : k.natAbs ≤ 2^63) :
    InSignedRange 127 ((q : Int)*k) := by
  apply symmetric_fit
  rw [Int.natAbs_mul, Int.natAbs_natCast]
  exact Nat.le_trans (Nat.mul_le_mul hq hk) (by decide)

/-- A residue equality retains its exact integer multiple witness. -/
def Congruent (q x y : Int) : Prop := ∃ k : Int, x - y = q*k

theorem common_factor_no_inverse {p q b : Int} (hp : 1 < p)
    (hpq : p ∣ q) (hpb : p ∣ b) : ¬ ∃ u, Congruent q (b*u) 1 := by
  rintro ⟨u,k,h⟩
  have hd : p ∣ b*u - 1 := Int.dvd_trans hpq ⟨k,h⟩
  have h1 := Int.dvd_sub (Int.dvd_mul_of_dvd_left hpb (c:=u)) hd
  have h2 : p ∣ (1:Int) := by
    have he : b*u-(b*u-1) = (1:Int) := by omega
    exact he ▸ h1
  have := Int.eq_one_of_dvd_one (by omega : 0 ≤ p) h2
  omega

theorem divisor_blocks_power_inverse {p b : Int} (hp : 1 < p) (e : Nat)
    (hpb : p ∣ b) : ¬ ∃ u, Congruent (p^(e+1)) (b*u) 1 := by
  apply common_factor_no_inverse hp _ hpb
  rw [Int.pow_succ, Int.mul_comm]
  exact Int.dvd_mul_right _ _

theorem cancel_common_factor {p q x y : Int} (hp : p ≠ 0) :
    Congruent (p*q) (p*x) (p*y) ↔ Congruent q x y := by
  constructor
  · rintro ⟨k,h⟩
    exact ⟨k, Int.eq_of_mul_eq_mul_left hp
      (by simpa only [Int.mul_sub, ← Int.mul_assoc] using h)⟩
  · rintro ⟨k,h⟩
    exact ⟨k, by rw [← Int.mul_sub, h, Int.mul_assoc]⟩

structure Certificate where
  numerator : Int
  denominator : Int
  inverse : Int
  residueMultiple : Int
  inverseMultiple : Int

def Valid (q A D : Nat) (r : Int) (c : Certificate) : Prop :=
  1 < q ∧ 0 < c.denominator ∧ c.denominator.natAbs ≤ D ∧
  c.numerator.natAbs ≤ A ∧
  c.numerator - r*c.denominator = (q : Int)*c.residueMultiple ∧
  c.denominator*c.inverse - 1 = (q : Int)*c.inverseMultiple

def check (q A D : Nat) (r : Int) (c : Certificate) : Bool :=
  decide (1 < q ∧ 0 < c.denominator ∧ c.denominator.natAbs ≤ D ∧
    c.numerator.natAbs ≤ A ∧
    c.numerator - r*c.denominator = (q : Int)*c.residueMultiple ∧
    c.denominator*c.inverse - 1 = (q : Int)*c.inverseMultiple)

theorem check_iff (q A D : Nat) (r : Int) (c : Certificate) :
    check q A D r c = true ↔ Valid q A D r c := by
  simp [check, Valid]

private theorem cross_multiple {q r a b c d k l : Int}
    (ha : a - r*b = q*k) (hc : c - r*d = q*l) :
    a*d - c*b = q*(k*d-l*b) := by
  have ha' : a = r*b + q*k := by omega
  have hc' : c = r*d + q*l := by omega
  rw [ha',hc',Int.add_mul,Int.add_mul,Int.mul_sub,← Int.mul_assoc,← Int.mul_assoc]
  have he : (r*b)*d = (r*d)*b := by ac_rfl
  omega

private theorem small_multiple_zero {q : Nat} {x k : Int}
    (h : x = (q : Int)*k) (small : x.natAbs < q) : x = 0 := by
  by_cases hk : k = 0
  · simp [h,hk]
  · rw [h, Int.natAbs_mul, Int.natAbs_natCast] at small
    have hp : 1 ≤ k.natAbs := by
      have hne : k.natAbs ≠ 0 := fun hz => hk (Int.natAbs_eq_zero.mp hz)
      omega
    have hm : q ≤ q*k.natAbs := by simpa using Nat.mul_le_mul_left q hp
    exact False.elim (Nat.not_le_of_gt small hm)

/-- Two accepted certificates give the same rational value, not necessarily the same pair. -/
theorem accepted_unique_value {q A D : Nat} {r : Int} {c d : Certificate}
    (wide : 2*A*D < q) (hc : check q A D r c = true) (hd : check q A D r d = true) :
    c.numerator*d.denominator = d.numerator*c.denominator := by
  rcases (check_iff q A D r c).mp hc with ⟨_,_,b1,a1,m1,_⟩
  rcases (check_iff q A D r d).mp hd with ⟨_,_,b2,a2,m2,_⟩
  have hbound : (c.numerator*d.denominator-d.numerator*c.denominator).natAbs ≤ 2*A*D := by
    calc
      _ ≤ (c.numerator*d.denominator).natAbs +
          (d.numerator*c.denominator).natAbs := Int.natAbs_sub_le _ _
      _ ≤ A*D + A*D := by
        rw [Int.natAbs_mul, Int.natAbs_mul]
        exact Nat.add_le_add (Nat.mul_le_mul a1 b2) (Nat.mul_le_mul a2 b1)
      _ = _ := by rw [Nat.mul_assoc, Nat.two_mul]
  have hz := small_multiple_zero (cross_multiple m1 m2) (Nat.lt_of_le_of_lt hbound wide)
  omega

theorem accepted_witnesses {q A D : Nat} {r : Int} {c : Certificate}
    (h : check q A D r c = true) :
    Congruent (q : Int) c.numerator (r*c.denominator) ∧
    Congruent (q : Int) (c.denominator*c.inverse) 1 := by
  rcases (check_iff q A D r c).mp h with ⟨_,_,_,_,hr,hi⟩
  exact ⟨⟨_,hr⟩,⟨_,hi⟩⟩

/-- At equality in the width threshold there need not be a unique value. -/
theorem strict_width_counterexample :
    ∃ c d : Certificate, check 2 1 1 1 c = true ∧ check 2 1 1 1 d = true ∧
      c.numerator*d.denominator ≠ d.numerator*c.denominator := by
  exact ⟨⟨1,1,1,0,0⟩, ⟨-1,1,1,-1,0⟩, by decide, by decide, by decide⟩

#print axioms signed_dot_safety
#print axioms common_factor_no_inverse
#print axioms cancel_common_factor
#print axioms accepted_unique_value
#print axioms widened_sub_product
#print axioms widened_modulus_product
#print axioms strict_width_counterexample
end SignalY.FixedWidthReconstruction
