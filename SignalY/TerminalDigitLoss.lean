import SignalY.ExactTerminalReduction
import SignalY.ExactInvisibleAnnihilator

/-! §7.329.2: count exact independent digits, including deleted rows. -/
namespace SignalY.TerminalDigitLoss
open SignalY.ExactTerminalReduction SignalY.InvisibleEndomorphisms
open SignalY.ExactInvisibleAnnihilator (count_const)

def active {q : Nat} (a : Fin q → Nat) (j : Fin q) := if 2 ≤ a j then 1 else 0

def width {q : Nat} (a : Fin q → Nat) (i j : Fin q) :=
  a i - (a i + 1 - a j)

theorem width_split {q : Nat} (a : Fin q → Nat) (pos : ∀ i, 0 < a i) (i j : Fin q) :
    width a i j = width (lower a) i j + active a j := by
  have hi := pos i
  have hj := pos j
  unfold width lower active
  split <;> omega

theorem inactive_zero {q : Nat} (a : Fin q → Nat) (i j : Fin q) (hj : a j ≤ 1) :
    width a i j = 0 ∧ width (lower a) i j = 0 := by
  unfold width lower
  omega

theorem deleted_row_width {q : Nat} (a : Fin q → Nat) (pos : ∀ i, 0 < a i)
    (i j : Fin q) (hi : a i = 1) :
    width (lower a) i j = 0 ∧ width a i j = active a j := by
  have h : width (lower a) i j = 0 := by simp [width, lower, hi]
  exact ⟨h, by rw [width_split a pos, h, Nat.zero_add]⟩

theorem sum_add {q : Nat} (f g : Fin q → Nat) :
    sumDepth (fun i => f i + g i) = sumDepth f + sumDepth g := by
  induction q with
  | zero => rfl
  | succ q ih =>
    simp only [sumDepth, ih]
    omega

def budget {q : Nat} (a : Fin q → Nat) :=
  sumDepth (fun i => sumDepth (width a i))

def activeCount {q : Nat} (a : Fin q → Nat) := sumDepth (active a)

theorem budget_split {q : Nat} (a : Fin q → Nat) (pos : ∀ i, 0 < a i) :
    budget a = budget (lower a) + q * activeCount a := by
  unfold budget activeCount
  have h (i : Fin q) : sumDepth (width a i) =
      sumDepth (width (lower a) i) + sumDepth (active a) := by
    have eq : width a i = fun j => width (lower a) i j + active a j :=
      funext (width_split a pos i)
    rw [eq, sum_add]
  rw [show (fun i => sumDepth (width a i)) = _ from funext h, sum_add, count_const]

abbrev Parameters {q : Nat} (p : Nat) (w : Fin q → Fin q → Nat) :=
  (i j : Fin q) → Fin (p ^ (w i j))

def matrixCodec {q : Nat} (p : Nat) (hp : 0 < p) (w : Fin q → Fin q → Nat) :
    FiniteCodec (Parameters p w) (p ^ sumDepth (fun i => sumDepth (w i))) := by
  let row (i : Fin q) := powerCodec p hp q (w i)
  let out := powerCodec p hp q (fun i => sumDepth (w i))
  refine ⟨fun x => out.encode (fun i => (row i).encode (x i)),
    fun r i => (row i).decode (out.decode r i), ?_, ?_⟩
  · intro x
    funext i
    rw [out.left, (row i).left]
  · intro r
    have eq : (fun i => (row i).encode ((row i).decode (out.decode r i))) =
        out.decode r := funext (fun i => (row i).right _)
    exact (congrArg out.encode eq).trans (out.right r)

def digitCodec {q : Nat} (p : Nat) (hp : 0 < p) (a : Fin q → Nat) :
    FiniteCodec (Parameters p (fun _ => active a)) (p ^ (q * activeCount a)) := by
  rw [← count_const q (activeCount a)]
  exact matrixCodec p hp _

theorem total_factor {q : Nat} (p : Nat) (a : Fin q → Nat) (pos : ∀ i, 0 < a i) :
    p ^ budget a = (p ^ budget (lower a)) * (p ^ (q * activeCount a)) := by
  rw [budget_split a pos, Nat.pow_add]

/-- In each normalized coefficient, reduction keeps the low digits. -/
theorem radix_split {q : Nat} (p : Nat) (a : Fin q → Nat) (pos : ∀ i, 0 < a i)
    (i j : Fin q) : p ^ width a i j = p ^ width (lower a) i j * p ^ active a j := by
  rw [width_split a pos, Nat.pow_add]

def coefficientCodec {q : Nat} (p : Nat) (hp : 0 < p) (a : Fin q → Nat)
    (pos : ∀ i, 0 < a i) (i j : Fin q) :
    FiniteCodec (Fin (p ^ width (lower a) i j) × Fin (p ^ active a j))
      (p ^ width a i j) := by
  rw [radix_split p a pos]
  have h : 0 < p ^ width (lower a) i j := Nat.pow_pos hp
  exact ⟨fun x => joinRadix x.1 x.2, fun x => (lowRadix h x, highRadix h x),
    fun ⟨l,k⟩ => Prod.ext (low_join h l k) (high_join h l k), join_low_high h⟩

theorem width_eq_freeDigits {q : Nat} (a : Fin q → Nat) (i j : Fin q) :
    width a i j = freeDigits (a i) (a j - 1) := by
  unfold width freeDigits
  omega

def normalizedEntry {q : Nat} (p : Nat) (a : Fin q → Nat) (i j : Fin q)
    (k : Nat) : Nat := p^(a i+1-a j)*k

theorem active_threshold {q : Nat} (a : Fin q → Nat) (i j : Fin q) (hj : 2 ≤ a j) :
    a i+1-a j + width a i j = a i := by
  unfold width
  omega

theorem modulus_split {q : Nat} (p : Nat) (a : Fin q → Nat) (i j : Fin q)
    (hj : 0 < a j) : p ^ a i = p^(a i+1-a j) * p^width a i j := by
  rw [← Nat.pow_add]
  congr 1
  unfold width
  omega

theorem normalized_parameters {q : Nat} (p : Nat) (hp : 0 < p) (a : Fin q → Nat)
    (i j : Fin q) (hj : 0 < a j) (c : Nat) :
    c < p ^ a i ∧ p^(a i+1-a j) ∣ c ↔
      ∃ k : Fin (p^width a i j), normalizedEntry p a i j k = c := by
  rw [modulus_split p a i j hj]
  constructor
  · rintro ⟨lt, k, rfl⟩
    exact ⟨⟨k, Nat.lt_of_mul_lt_mul_left lt⟩, rfl⟩
  · rintro ⟨k, rfl⟩
    exact ⟨Nat.mul_lt_mul_of_pos_left k.isLt (Nat.pow_pos hp), k, rfl⟩

theorem normalized_unique {q : Nat} (p : Nat) (hp : 0 < p) (a : Fin q → Nat)
    (i j : Fin q) : Function.Injective (normalizedEntry p a i j) :=
  fun _ _ h => Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hp) h

theorem reduced_normalized_entry {q : Nat} (p : Nat)
    (a : Fin q → Nat) (pos : ∀ i, 0 < a i) (i j : Fin q) (k : Nat) :
    normalizedEntry p a i j k % p^(lower a i) =
      normalizedEntry p (lower a) i j (k % p^width (lower a) i j) := by
  unfold normalizedEntry
  rw [depth_unchanged a pos]
  by_cases hj : 2 ≤ a j
  · rw [modulus_split p (lower a) i j (by have := pos j; simp [lower]; omega),
        depth_unchanged a pos, Nat.mul_mod_mul_left]
  · have hz := (inactive_zero a i j (by omega)).2
    rw [hz, Nat.pow_zero, Nat.mod_one, Nat.mul_zero]
    apply Nat.mod_eq_zero_of_dvd
    apply Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow p _)
    have hi := pos i
    unfold lower
    omega

theorem terminal_digit_weight {q : Nat} (p : Nat) (a : Fin q → Nat)
    (pos : ∀ i, 0 < a i) (i j : Fin q) (hj : 2 ≤ a j) (d : Nat) :
    normalizedEntry p a i j (p^width (lower a) i j*d) = p^(lower a i)*d := by
  unfold normalizedEntry
  rw [← Nat.mul_assoc, ← Nat.pow_add]
  have h := active_threshold a i j hj
  have w := width_split a pos i j
  simp only [active, hj, ite_true] at w
  have hi := pos i
  have ei : (a i+1-a j)+width (lower a) i j = lower a i := by
    change _ = a i-1
    omega
  rw [ei]

theorem deleted_source_coefficient {q : Nat} (p : Nat) (hp : 0 < p) (a : Fin q → Nat)
    (i j : Fin q) (hj : a j = 0) (c : Nat) :
    (c < p ^ a i ∧ p^(a i+1-a j) ∣ c) ↔ c = 0 := by
  constructor
  · rintro ⟨lt, h⟩
    have dv : p ^ a i ∣ c := Nat.dvd_trans (Nat.pow_dvd_pow p (by omega)) h
    exact Nat.eq_zero_of_dvd_of_lt dv lt
  · rintro rfl
    simp only [Nat.dvd_zero, and_true]
    exact Nat.pow_pos hp

theorem terminal_add (p h x y : Nat) :
    (p^h*x + p^h*y) % (p^(h+1)) = p^h*((x+y)%p) := by
  rw [← Nat.mul_add, Nat.pow_succ, Nat.mul_mod_mul_left]

#print axioms budget_split
#print axioms digitCodec
#print axioms coefficientCodec
#print axioms reduced_normalized_entry
#print axioms terminal_digit_weight
#print axioms terminal_add

end SignalY.TerminalDigitLoss
