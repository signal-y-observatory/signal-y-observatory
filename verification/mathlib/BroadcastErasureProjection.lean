import Lean

namespace BroadcastErasureProjection

abbrev Input := Bool × Bool × Bool × Bool
abbrev Kept := Bool × Bool × Bool
abbrev Joint := Bool × Bool × Option Bool

def project : Input → Kept
  | (a,b,c,_) => (a,b,c)

def representative : Kept → Input
  | (a,b,c) => (a,b,c,false)

def read (survives : Bool) : Kept → Joint
  | (a,b,c) => (a,b,if survives then some c else none)

def original (survives : Bool) (x : Input) : Joint :=
  read survives (project x)

def receiverOne (y : Joint) : Bool × Option Bool := (y.1, y.2.2)
def receiverTwo (y : Joint) : Bool × Option Bool := (y.2.1, y.2.2)

theorem readings_join (y : Joint) :
    ((receiverOne y).1, (receiverTwo y).1, (receiverOne y).2) = y := by
  rcases y with ⟨a,b,c⟩
  rfl

theorem codes_project_and_lift {M : Type} {n : Nat} (survives : Fin n → Bool)
    (enc : M → Fin n → Input) (qenc : M → Fin n → Kept) (m : M) :
    (fun i => original (survives i) (enc m i)) =
      (fun i => read (survives i) (project (enc m i))) ∧
    (fun i => original (survives i) (representative (qenc m i))) =
      (fun i => read (survives i) (qenc m i)) := by
  refine ⟨rfl, ?_⟩
  funext i
  generalize qenc m i = q
  rcases q with ⟨a,b,c⟩
  rfl

def delta : Kept → Kept → Kept
  | (a,b,c),(u,v,w) => (Bool.xor a u, Bool.xor b v, Bool.xor c w)

-- Pad an erased coordinate by zero for algebra only. Its Option marker
-- remains part of the actual reading and cannot be replaced by that zero.
def padded : Joint → Kept
  | (a,b,c) => (a,b,c.getD false)

theorem transports_displacement_for_fixed_mask (s : Bool) (A B : Kept) :
    delta (padded (read s B)) (padded (read s A)) =
      padded (read s (delta B A)) := by
  rcases A with ⟨a,b,c⟩
  rcases B with ⟨u,v,w⟩
  cases s <;> rfl

theorem delivered_fiber (A B : Kept) : read true A = read true B ↔ A = B := by
  constructor
  · intro h
    have h' := congrArg padded h
    rcases A with ⟨a,b,c⟩
    rcases B with ⟨u,v,w⟩
    exact h'
  · intro h
    exact congrArg (read true) h

theorem erased_fiber (A B : Kept) :
    read false A = read false B ↔ A.1 = B.1 ∧ A.2.1 = B.2.1 := by
  rcases A with ⟨a,b,c⟩
  rcases B with ⟨u,v,w⟩
  simp [read]

theorem witness_recovers_original (s : Bool) (x : Input) :
    let y := original s x
    (y.1, y.2.1, y.2.2.getD x.2.2.1, x.2.2.2) = x := by
  rcases x with ⟨a,b,c,d⟩
  cases s <;> rfl

def bits := [false, true]
def domain : List Kept :=
  bits.flatMap fun a => bits.flatMap fun b => bits.map fun c => (a,b,c)

theorem joint_counts :
    ((domain.map (read true)).eraseDups).length = 8 ∧
    ((domain.map (read false)).eraseDups).length = 4 := by decide

-- Each ticket is equally likely. False erases, true delivers.
def half : List Bool := [true, true, false, false]
def quarter : List Bool := [true, false, false, false]

theorem same_possible_readings (x : Kept) :
    ∀ y : Joint, y ∈ half.map (fun s => read s x) ↔
      y ∈ quarter.map (fun s => read s x) := by
  intro y
  by_cases ht : y = read true x <;> by_cases hf : y = read false x <;>
    simp [half, quarter, ht, hf]

theorem different_delivery_counts : half.count true = 2 ∧ quarter.count true = 1 :=
  by decide

def numerator (tickets : List Bool) : Nat :=
  2 * tickets.length + tickets.count true

-- Exact rational comparisons by cross multiplication; denominators positive.
theorem exact_rate_values :
    0 < half.length ∧ 0 < quarter.length ∧
    2 * numerator half = 5 * half.length ∧
    4 * numerator quarter = 9 * quarter.length ∧
    numerator half * quarter.length ≠ numerator quarter * half.length := by decide

#print axioms readings_join
#print axioms codes_project_and_lift
#print axioms transports_displacement_for_fixed_mask
#print axioms delivered_fiber
#print axioms erased_fiber
#print axioms witness_recovers_original
#print axioms joint_counts
#print axioms same_possible_readings
#print axioms different_delivery_counts
#print axioms exact_rate_values
end BroadcastErasureProjection
