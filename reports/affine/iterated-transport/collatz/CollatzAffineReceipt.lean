import Lean

namespace CollatzAffineReceipt

def T (n : Nat) : Nat := if n % 2 = 0 then n / 2 else 3*n+1

def orbit : Nat → Nat → Nat
  | 0, n => n
  | k+1, n => orbit k (T n)

/-- false = even branch, true = odd branch. -/
def legal : List Bool → Nat → Prop
  | [], _ => True
  | false::w, n => n%2=0 ∧ legal w (T n)
  | true::w, n => n%2=1 ∧ legal w (T n)

def follow (w : List Bool) (n : Nat) : Nat := orbit w.length n

def D : List Bool → Nat
  | [] => 1
  | false::w => 2*D w
  | true::w => D w

def A : List Bool → Nat
  | [] => 1
  | false::w => A w
  | true::w => 3*A w

def C : List Bool → Nat
  | [] => 0
  | false::w => 2*C w
  | true::w => A w+C w

theorem even_step (n : Nat) (h : n%2=0) : 2*T n=n := by
  simp [T,h]
  omega

theorem odd_step (n : Nat) (h : n%2=1) : T n=3*n+1 := by
  have hn : n%2≠0 := by omega
  simp [T,hn]

/-- Each legal finite branch itinerary has an exact affine receipt. -/
theorem affine_receipt (w : List Bool) (n : Nat) (h : legal w n) :
    D w * follow w n = A w*n + C w := by
  induction w generalizing n with
  | nil => simp [D,A,C,follow,orbit]
  | cons b w ih =>
    cases b
    · obtain ⟨he, hw⟩ := h
      have ht := ih (T n) hw
      change (2*D w)*follow w (T n) = A w*n+2*C w
      calc
        _ = 2*(D w*follow w (T n)) := by rw [Nat.mul_assoc]
        _ = 2*(A w*T n+C w) := by rw [ht]
        _ = A w*(2*T n)+2*C w := by rw [Nat.mul_add]; ac_rfl
        _ = _ := by rw [even_step n he]
    · obtain ⟨ho,hw⟩ := h
      have ht := ih (T n) hw
      change D w*follow w (T n)= (3*A w)*n+(A w+C w)
      rw [ht,odd_step n ho,Nat.mul_add,Nat.mul_one]
      ac_rfl

/-- The common additive offset cancels, with no truncated subtraction. -/
theorem transported_lock (w : List Bool) (a b : Nat)
    (ha : legal w a) (hb : legal w b) :
    D w * follow w b + A w*a = D w * follow w a + A w*b := by
  rw [affine_receipt w a ha,affine_receipt w b hb]
  ac_rfl

def itinerary : Nat → Nat → List Bool
  | 0, _ => []
  | k+1, n => decide (n%2=1) :: itinerary k (T n)

theorem itinerary_legal (k n : Nat) : legal (itinerary k n) n := by
  induction k generalizing n with
  | zero => trivial
  | succ k ih =>
    by_cases he : n%2=0
    · have hn : ¬ n%2=1 := by omega
      simpa [itinerary,legal,he,hn] using ih (T n)
    · have hn : n%2=1 := by omega
      simpa [itinerary,legal,hn] using ih (T n)

theorem itinerary_length (k n : Nat) : (itinerary k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [itinerary,ih]

theorem every_finite_orbit (k n : Nat) :
    D (itinerary k n)*orbit k n = A (itinerary k n)*n + C (itinerary k n) := by
  have h := affine_receipt (itinerary k n) n (itinerary_legal k n)
  simpa [follow,itinerary_length] using h

def recover (odd : Bool) (y : Nat) : Nat :=
  if odd then (y-1)/3 else 2*y

theorem branch_recovery (n : Nat) : recover (decide (n%2=1)) (T n)=n := by
  by_cases he : n%2=0
  · have hn : ¬ n%2=1 := by omega
    simpa [recover,hn] using even_step n he
  · have hn : n%2=1 := by omega
    simp [recover,hn,odd_step n hn]

theorem projection_collision : T 1 = T 8 ∧ 1≠8 := by decide

theorem two_power_reaches_one (k : Nat) : orbit k (2^k)=1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [orbit,Nat.pow_succ]
    have h : T (2^k*2)=2^k := by simp [T]
    rw [h]
    exact ih

set_option maxRecDepth 10000 in
theorem orbit_27 : orbit 111 27=1 := by decide

/-- The requested universal statement is defined, not asserted. -/
def CollatzConjecture : Prop := ∀ n : Nat, 0<n → ∃ k : Nat, orbit k n=1

#print axioms affine_receipt
#print axioms transported_lock
#print axioms every_finite_orbit
#print axioms branch_recovery
#print axioms projection_collision
#print axioms two_power_reaches_one
#print axioms orbit_27

end CollatzAffineReceipt
