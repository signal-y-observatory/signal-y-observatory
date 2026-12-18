import Lean

namespace SignalY.BroadcastFiniteRepair

abbrev Ack := Bool × Bool
structure Packet where
  tag : Nat
  value : Bool
  deriving DecidableEq, Repr
abbrev Queue := List Packet × List Packet

def observed (ack : Bool) (wire : Bool) : Option Bool :=
  if ack then some wire else none

/-- End of a fresh transmission attempt, from the intended receiver's perspective. -/
inductive First where
  | retry (p : Packet)
  | delivered (p : Packet)
  | overheard (p : Packet)
  deriving DecidableEq, Repr

def firstAttempt (p : Packet) (intended other : Bool) : First :=
  match observed intended p.value, observed other p.value with
  | some b, _ => .delivered ⟨p.tag,b⟩
  | none, some b => .overheard ⟨p.tag,b⟩
  | none, none => .retry p

theorem queue_entry_has_real_opposite_receipt (p q : Packet) (own other : Bool) :
    firstAttempt p own other = .overheard q ↔
      own = false ∧ other = true ∧ p = q := by
  cases p; cases q; cases own <;> cases other <;> simp [firstAttempt, observed]

theorem joint_miss_is_retry (p : Packet) : firstAttempt p false false = .retry p := rfl

def transmit (l r : Option Packet) : Bool :=
  Bool.xor (l.map Packet.value |>.getD false) (r.map Packet.value |>.getD false)

/-- Tags come from the public schedule; the opposite packet's value must be a local receipt. -/
def decode (own expectedOpposite : Option Nat) (reading : Option Bool)
    (side : Option Packet) : Option Packet := do
  let id ← own
  let y ← reading
  let b ← match expectedOpposite with
    | none => some false
    | some sid => do
      let p ← side
      if p.tag = sid then some p.value else none
  pure ⟨id, Bool.xor y b⟩

def recover (own opposite : Option Packet) (ack wire : Bool) : Option Packet :=
  decode (own.map Packet.tag) (opposite.map Packet.tag) (observed ack wire) opposite

theorem recover_exact_head (own opposite : Option Packet) (ack : Bool) :
    recover own opposite ack (transmit own opposite) = if ack then own else none := by
  cases own with
  | none => cases ack <;> rfl
  | some p =>
    rcases p with ⟨i,a⟩
    cases opposite with
    | none => cases ack <;> cases a <;> rfl
    | some q =>
      rcases q with ⟨j,b⟩
      cases ack <;> cases a <;> cases b <;>
        simp [recover,decode,observed,transmit,Bool.xor]

theorem transmit_comm (l r : Option Packet) : transmit l r = transmit r l := by
  unfold transmit
  apply Bool.xor_comm

structure Result where
  left : List Packet
  right : List Packet
  pending : Queue
  deriving DecidableEq, Repr

/-- The wire depends on the pre-slot queue only, not this slot's ACKs. -/
def step (q : Queue) (ack : Ack) : Result :=
  let l := q.1.head?
  let r := q.2.head?
  let wire := transmit l r
  ⟨(recover l r ack.1 wire).toList, (recover r l ack.2 wire).toList,
   (if ack.1 then q.1.drop 1 else q.1, if ack.2 then q.2.drop 1 else q.2)⟩

def merge (a b : Result) : Result := ⟨a.left ++ b.left,a.right ++ b.right,b.pending⟩

def run (q : Queue) : List Ack → Result
  | [] => ⟨[],[],q⟩
  | mask::rest =>
    let s := step q mask
    merge s (run s.pending rest)

def successes (pick : Ack → Bool) (masks : List Ack) : Nat :=
  (masks.filter pick).length

theorem decode_step_left (q : Queue) (ack : Ack) :
    (step q ack).left = q.1.take (if ack.1 then 1 else 0) := by
  simp only [step, recover_exact_head]
  cases q.1 <;> cases ack.1 <;> rfl

theorem decode_step_right (q : Queue) (ack : Ack) :
    (step q ack).right = q.2.take (if ack.2 then 1 else 0) := by
  change (recover q.2.head? q.1.head? ack.2 (transmit q.1.head? q.2.head?)).toList = _
  rw [transmit_comm q.1.head? q.2.head?, recover_exact_head]
  cases q.2 <;> cases ack.2 <;> rfl

theorem split_take (q : List Packet) (x : Bool) (n : Nat) :
    q.take (if x then 1 else 0) ++ (if x then q.drop 1 else q).take n =
      q.take (if x then n+1 else n) := by
  cases x <;> cases q <;> simp

theorem split_drop (q : List Packet) (x : Bool) (n : Nat) :
    (if x then q.drop 1 else q).drop n = q.drop (if x then n+1 else n) := by
  cases x <;> cases q <;> simp

/-- An exact prefix is decoded, and exactly the untouched suffix remains, for every finite mask trace. -/
theorem exact_for_every_trace (q : Queue) (masks : List Ack) :
    (run q masks).left = q.1.take (successes Prod.fst masks) ∧
    (run q masks).right = q.2.take (successes Prod.snd masks) ∧
    (run q masks).pending =
      (q.1.drop (successes Prod.fst masks), q.2.drop (successes Prod.snd masks)) := by
  induction masks generalizing q with
  | nil => simp [run,successes]
  | cons ack masks ih =>
    have ⟨hl,hr,hq⟩ := ih (step q ack).pending
    simp only [run,merge]
    rw [hl,hr,hq,decode_step_left,decode_step_right]
    simp only [step,split_take,split_drop,successes,List.filter_cons]
    cases ack with
    | mk a b => cases a <;> cases b <;> simp

theorem drained_when_enough_deliveries (q : Queue) (masks : List Ack)
    (hl : q.1.length ≤ successes Prod.fst masks)
    (hr : q.2.length ≤ successes Prod.snd masks) :
    run q masks = ⟨q.1,q.2,([],[])⟩ := by
  rcases h : run q masks with ⟨l,r,p⟩
  have ⟨a,b,c⟩ := exact_for_every_trace q masks
  rw [h] at a b c
  simp [List.take_of_length_le hl,List.take_of_length_le hr,
        List.drop_of_length_le hl,List.drop_of_length_le hr] at a b c
  simp [a,b,c]

theorem wrong_tag_blocks (own expected actual : Nat) (reading side : Bool)
    (h : actual ≠ expected) :
    decode (some own) (some expected) (some reading) (some ⟨actual,side⟩) = none := by
  simp [decode,h]

theorem missing_side_blocks (own expected : Nat) (reading : Bool) :
    decode (some own) (some expected) (some reading) none = none := rfl

theorem same_wire_opposite_own_bits :
    transmit (some ⟨1,false⟩) (some ⟨2,false⟩) =
    transmit (some ⟨1,true⟩) (some ⟨2,true⟩) ∧ false ≠ true := by decide

def mixedTrace : List Ack := [(false,false),(true,false),(false,true),(true,true),(false,true)]
theorem mixed_trace_with_uncoded_tail :
    run ([⟨0,true⟩,⟨1,false⟩],[⟨2,true⟩,⟨3,true⟩,⟨4,false⟩]) mixedTrace =
    ⟨[⟨0,true⟩,⟨1,false⟩],[⟨2,true⟩,⟨3,true⟩,⟨4,false⟩],([],[])⟩ := by decide

/-- Phase one retries the same addressed bit. It stops at the first nonempty receipt. -/
def audition (p : Packet) : List Ack → First
  | [] => .retry p
  | a::rest =>
    match firstAttempt p a.1 a.2 with
    | .retry _ => audition p rest
    | result => result

def firstReceipt (masks : List Ack) : Option Ack :=
  masks.find? (fun a => a.1 || a.2)

theorem witness_from_first_success (p q : Packet) (masks : List Ack) :
    audition p masks = .overheard q ↔
      firstReceipt masks = some (false,true) ∧ p = q := by
  induction masks with
  | nil => simp [audition,firstReceipt]
  | cons a masks ih =>
    rcases a with ⟨a,b⟩
    cases a <;> cases b <;>
      simp [audition,firstAttempt,observed,firstReceipt,ih] at *

abbrev Attempts := List (Packet × List Ack)
-- ACK order in each attempt record is (intended receiver, other receiver).
def seed (attempts : Attempts) : List Packet :=
  attempts.filterMap (fun (p,masks) =>
    match audition p masks with
    | .overheard r => some r
    | _ => none)

theorem every_seed_has_matching_earlier_reading (attempts : Attempts) (q : Packet) :
    q ∈ seed attempts ↔
      ∃ masks : List Ack, (q,masks) ∈ attempts ∧ firstReceipt masks = some (false,true) := by
  unfold seed
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨p,masks⟩,hmem,hval⟩
    cases h : audition p masks with
    | retry r => simp [h] at hval
    | delivered r => simp [h] at hval
    | overheard r =>
      simp [h] at hval
      subst r
      rcases (witness_from_first_success p q masks).mp h with ⟨has,rfl⟩
      exact ⟨masks,hmem,has⟩
  · rintro ⟨masks,hmem,has⟩
    refine ⟨(q,masks),hmem,?_⟩
    simp [(witness_from_first_success q q masks).mpr ⟨has,rfl⟩]

-- The tag is an address, not authentication of the value stored at it.
theorem wrong_value_at_correct_tag_changes_decoded_bit :
    decode (some 1) (some 2) (some false) (some ⟨2,false⟩) = some ⟨1,false⟩ ∧
    decode (some 1) (some 2) (some false) (some ⟨2,true⟩) = some ⟨1,true⟩ := by decide

theorem repair_seeded_queues (left right : Attempts) (trace : List Ack)
    (hl : (seed left).length ≤ successes Prod.fst trace)
    (hr : (seed right).length ≤ successes Prod.snd trace) :
    run (seed left,seed right) trace = ⟨seed left,seed right,([],[])⟩ :=
  drained_when_enough_deliveries _ _ hl hr

theorem replay_from_earlier_actual_reads :
    let left : Attempts :=
      [(⟨0,true⟩,[(false,false),(false,true)]),
       (⟨1,false⟩,[(false,true)]),
       (⟨5,true⟩,[(true,false),(false,true)]),
       (⟨6,false⟩,[(false,false)])]
    let right : Attempts :=
      [(⟨2,true⟩,[(false,true)]),
       (⟨3,true⟩,[(false,false),(false,true)]),
       (⟨4,false⟩,[(false,true)])]
    run (seed left,seed right) mixedTrace =
      ⟨[⟨0,true⟩,⟨1,false⟩],[⟨2,true⟩,⟨3,true⟩,⟨4,false⟩],([],[])⟩ := by decide

#print axioms replay_from_earlier_actual_reads
#print axioms wrong_value_at_correct_tag_changes_decoded_bit
#print axioms witness_from_first_success
#print axioms every_seed_has_matching_earlier_reading
#print axioms repair_seeded_queues
#print axioms queue_entry_has_real_opposite_receipt
#print axioms exact_for_every_trace
#print axioms drained_when_enough_deliveries
#print axioms missing_side_blocks
#print axioms wrong_tag_blocks
#print axioms same_wire_opposite_own_bits
#print axioms mixed_trace_with_uncoded_tail
end SignalY.BroadcastFiniteRepair
