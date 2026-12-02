import SignalY.AtomicConservation
namespace SignalY.AtomicInteraction
open AtomicConstitution AtomicConservation
abbrev Pair := Atom × Atom
def totalCharge (p : Pair) : Int := charge p.1 + charge p.2
def step (p : Pair) (k : Nat) : Pair := if k <= p.1.electrons then transfer p.1 p.2 k else p
def replay (p : Pair) : List Nat -> Pair
| [] => p
| k::ks => replay (step p k) ks
theorem step_charge (p : Pair) (k : Nat) : totalCharge (step p k) = totalCharge p := by
  unfold step
  split
  next h => exact charge_conserved p.1 p.2 k h
  next => rfl
theorem replay_charge (p : Pair) (ks : List Nat) : totalCharge (replay p ks) = totalCharge p := by
  induction ks generalizing p with
  | nil => rfl
  | cons k ks ih => exact (ih (step p k)).trans (step_charge p k)
open SignalY.CompressedTransport
theorem packed_replay (p : Pair) (ks : List Nat) (n : Nat) : transport (fun x y => totalCharge (replay p ks) = totalCharge p ∧ x = y) (pack n) (pack n) := by
  exact (relation_recovery _ _ _).mpr ⟨replay_charge p ks,rfl⟩
#print axioms step_charge
#print axioms replay_charge
#print axioms packed_replay
end SignalY.AtomicInteraction