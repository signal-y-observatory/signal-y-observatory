import Lean

namespace BroadcastErasureCoupling

abbrev Input := Bool × Bool × Bool × Bool
abbrev Ticket := Bool × Bool
abbrev Reading := Bool × Option Bool

def masks (separate : Bool) (t : Ticket) : Ticket :=
  (t.1, if separate then t.2 else t.1)

def sharedBit (keep c : Bool) : Option Bool :=
  if keep then some c else none

def observe (separate : Bool) (t : Ticket) (x : Input) : Reading × Reading :=
  ((x.1, sharedBit (masks separate t).1 x.2.2.1),
   (x.2.1, sharedBit (masks separate t).2 x.2.2.1))

def swapTape {n : Nat} (t : Fin n → Ticket) : Fin n → Ticket :=
  fun i => ((t i).2, (t i).1)

theorem swap_tape_twice {n : Nat} (t : Fin n → Ticket) :
    swapTape (swapTape t) = t := by
  funext i
  change ((t i).1, (t i).2) = t i
  rfl

-- Receiver 1 sees the identical block on the very same tape. Receiver 2
-- sees the identical block after an invertible relabeling of the tape.
theorem separate_readings_match {n : Nat} (x : Fin n → Input) (t : Fin n → Ticket) :
    (fun i => (observe true (t i) (x i)).1) =
      (fun i => (observe false (t i) (x i)).1) ∧
    (fun i => (observe true (t i) (x i)).2) =
      (fun i => (observe false (swapTape t i) (x i)).2) := by
  exact ⟨rfl, rfl⟩

theorem decoders_match_after_tape_relabeling {n : Nat} {M₁ M₂ : Type}
    (enc : M₁ × M₂ → Fin n → Input)
    (dec₁ : (Fin n → Reading) → M₁) (dec₂ : (Fin n → Reading) → M₂)
    (m : M₁ × M₂) (t : Fin n → Ticket) :
    (dec₁ (fun i => (observe true (t i) (enc m i)).1) = m.1 ↔
      dec₁ (fun i => (observe false (t i) (enc m i)).1) = m.1) ∧
    (dec₂ (fun i => (observe true (t i) (enc m i)).2) = m.2 ↔
      dec₂ (fun i => (observe false (swapTape t i) (enc m i)).2) = m.2) := by
  obtain ⟨e₁,e₂⟩ := separate_readings_match (enc m) t
  rw [e₁,e₂]
  exact ⟨Iff.rfl,Iff.rfl⟩

def tickets : List Ticket := [(false,false),(false,true),(true,false),(true,true)]

def deliveredOnce (m : Ticket) : Bool := m.1 || m.2
def deliveredTwice (m : Ticket) : Bool := m.1 && m.2

theorem chance_counts :
    (tickets.filter (fun t => (masks false t).1)).length = 2 ∧
    (tickets.filter (fun t => (masks true t).1)).length = 2 ∧
    (tickets.filter (fun t => (masks false t).2)).length = 2 ∧
    (tickets.filter (fun t => (masks true t).2)).length = 2 ∧
    (tickets.filter (fun t => deliveredOnce (masks false t))).length = 2 ∧
    (tickets.filter (fun t => deliveredOnce (masks true t))).length = 3 ∧
    (tickets.filter (fun t => deliveredTwice (masks false t))).length = 2 ∧
    (tickets.filter (fun t => deliveredTwice (masks true t))).length = 1 := by decide

def pool (y : Reading × Reading) : Bool × Bool × Option Bool :=
  let c := match y.1.2 with
    | some bit => some bit
    | none => y.2.2
  (y.1.1, y.2.1, c)

theorem pooled_reading_exact (mode : Bool) (t : Ticket) (x : Input) :
    pool (observe mode t x) =
      (x.1, x.2.1, sharedBit (deliveredOnce (masks mode t)) x.2.2.1) := by
  rcases t with ⟨u,v⟩
  cases mode <;> cases u <;> cases v <;> rfl

theorem joint_readings_not_interchangeable :
    let x : Input := (false,false,true,false)
    (observe true (true,false) x).1.2 = some true ∧
    (observe true (true,false) x).2.2 = none ∧
    (∀ t : Ticket, observe false t x ≠ observe true (true,false) x) := by
  dsimp
  refine ⟨rfl,rfl,?_⟩
  rintro ⟨u,v⟩
  cases u <;> cases v <;> decide

def cost (failed : Bool) : Nat := if failed then 1 else 0

theorem both_error_bounds (a b : Bool) :
    cost a ≤ cost (a || b) ∧ cost b ≤ cost (a || b) ∧
    cost (a || b) ≤ cost a + cost b := by
  cases a <;> cases b <;> decide

#print axioms swap_tape_twice
#print axioms separate_readings_match
#print axioms decoders_match_after_tape_relabeling
#print axioms chance_counts
#print axioms pooled_reading_exact
#print axioms joint_readings_not_interchangeable
#print axioms both_error_bounds
end BroadcastErasureCoupling
