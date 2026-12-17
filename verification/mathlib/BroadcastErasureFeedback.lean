import Lean

namespace BroadcastErasureFeedback

abbrev Ack := Bool × Bool

def masks (independent : Bool) (ticket : Ack) : Ack :=
  (ticket.1, if independent then ticket.2 else ticket.1)

def oneSided (ack : Ack) : Bool := Bool.xor ack.1 ack.2

theorem matched_has_no_one_sided_witness (t : Ack) :
    oneSided (masks false t) = false := by
  rcases t with ⟨a,b⟩
  cases a <;> rfl

theorem no_ack_rate_change_for_one_receiver :
    let ts : List Ack := [(false,false),(false,true),(true,false),(true,true)]
    (ts.filter (fun t => (masks true t).1)).length = 2 ∧
    (ts.filter (fun t => (masks true t).2)).length = 2 ∧
    (ts.filter (fun t => (masks false t).1)).length = 2 ∧
    (ts.filter (fun t => (masks false t).2)).length = 2 ∧
    (ts.filter (fun t => oneSided (masks true t))).length = 2 := by decide

def send (left right : Option Bool) : Bool :=
  Bool.xor (left.getD false) (right.getD false)

-- A nonempty opposite queue head is known from the earlier one-sided
-- delivery. Padding an empty queue with zero needs no inferred witness.
theorem receiver_one_recovers (a : Bool) (right : Option Bool) :
    Bool.xor (send (some a) right) (right.getD false) = a := by
  cases right with
  | none => cases a <;> rfl
  | some b => cases a <;> cases b <;> rfl

theorem receiver_two_recovers (left : Option Bool) (b : Bool) :
    Bool.xor (send left (some b)) (left.getD false) = b := by
  cases left with
  | none => cases b <;> rfl
  | some a => cases a <;> cases b <;> rfl

def advance (q : List Bool × List Bool) (ack : Ack) : List Bool × List Bool :=
  (if ack.1 then q.1.drop 1 else q.1, if ack.2 then q.2.drop 1 else q.2)

theorem one_ack_removes_only_its_witnessed_head (a b : Bool) (l r : List Bool) :
    advance (a::l,b::r) (true,false) = (l,b::r) ∧
    advance (a::l,b::r) (false,true) = (a::l,r) ∧
    advance (a::l,b::r) (false,false) = (a::l,b::r) ∧
    advance (a::l,b::r) (true,true) = (l,r) :=
  ⟨rfl,rfl,rfl,rfl⟩

-- Clear denominators in the scheduling calculation:
-- 8m/3 + 2m/3 = (10/3)m uses for 2m messages' shared bits.
def phaseOneNumerator (m : Nat) := 8*m
def phaseTwoNumerator (m : Nat) := 2*m

theorem phase_arithmetic (m : Nat) :
    phaseOneNumerator m + phaseTwoNumerator m = 10*m ∧
    5*(2*(10*m) + 3*(2*m)) = 13*(10*m) := by
  simp only [phaseOneNumerator, phaseTwoNumerator]
  omega

-- The two information-theoretic bounds are assumptions in this lemma.
-- Lean checks their sum at any common positive denominator.
theorem combine_genie_bounds (r₁ r₂ scale : Nat)
    (h₁ : 6*r₁ + 4*r₂ ≤ 13*scale)
    (h₂ : 4*r₁ + 6*r₂ ≤ 13*scale) :
    5*(r₁+r₂) ≤ 13*scale := by omega

theorem exact_rate_order : 5* (5 : Nat) < 2*13 ∧ 4*13 < 5*11 := by decide

#print axioms matched_has_no_one_sided_witness
#print axioms no_ack_rate_change_for_one_receiver
#print axioms receiver_one_recovers
#print axioms receiver_two_recovers
#print axioms one_ack_removes_only_its_witnessed_head
#print axioms phase_arithmetic
#print axioms combine_genie_bounds
#print axioms exact_rate_order
end BroadcastErasureFeedback
