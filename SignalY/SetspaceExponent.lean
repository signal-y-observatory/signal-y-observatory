import SignalY.SetspacePrime
namespace SignalY.SetspaceExponent
open SignalY.SetspacePrime
def eval : List (Nat × Nat) → Nat
  | [] => 1
  | (p,e)::xs => p^e * eval xs
def carrier : List Nat → Nat → Prop
  | [], n => n = 1
  | p::ps, n => extend (carrier ps) p n
def bases : List (Nat × Nat) → List Nat := List.map Prod.fst
theorem eval_append (a b : List (Nat × Nat)) :
    eval (a++b) = eval a * eval b := by
  induction a with
  | nil => simp [eval]
  | cons x xs ih =>
    rcases x with ⟨p,e⟩
    simp [eval,ih,Nat.mul_assoc]
theorem carrier_closed (ps : List Nat) : Closed (carrier ps) := by
  induction ps with
  | nil =>
    refine ⟨rfl, ?_⟩
    intro a b ha hb
    change a = 1 at ha
    change b = 1 at hb
    simp [carrier,ha,hb]
  | cons p ps ih => exact extend_closed (carrier ps) p ih
theorem eval_member (xs : List (Nat × Nat)) :
    carrier (bases xs) (eval xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨p,e⟩
    exact ⟨eval xs,e,ih,Nat.mul_comm _ _⟩
theorem member_eval (ps : List Nat) (n : Nat) (h : carrier ps n) :
    ∃ xs, bases xs = ps ∧ eval xs = n := by
  induction ps generalizing n with
  | nil =>
    exact ⟨[],rfl,h.symm⟩
  | cons p ps ih =>
    obtain ⟨m,e,hm,he⟩ := h
    obtain ⟨xs,hb,hv⟩ := ih m hm
    refine ⟨(p,e)::xs, ?_, ?_⟩
    · simp [bases] at hb ⊢
      exact hb
    · simp [eval,hv,he,Nat.mul_comm]
theorem exponent_advance (p e : Nat) (xs : List (Nat × Nat)) :
    eval ((p,e+1)::xs) = p * eval ((p,e)::xs) := by
  simp only [eval,Nat.pow_succ]
  ac_rfl
theorem affine_exponent (a b c : Int) :
    SignalY.AffineHeap.movement a b c - a = c-b :=
  SignalY.AffineHeap.displacement a b c
#print axioms eval_append
#print axioms carrier_closed
#print axioms eval_member
#print axioms member_eval
#print axioms exponent_advance
#print axioms affine_exponent
end SignalY.SetspaceExponent
