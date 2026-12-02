import SignalY.AffineEuclideanRecovery
import SignalY.AtomicHistory
import SignalY.AtomicNuclearBridge
namespace SignalY.AffineAtomicRecovery
open SignalY.ThreeLatticeSequence SignalY.AffineEuclideanRecovery SignalY.AtomicInteraction SignalY.AtomicConstitution SignalY.NuclearTransition
 def historyRoot (ks : List Nat) : Tracework.Rel Nat Nat := fun i k => ks[i]? = some k
 theorem locked_history {n k : Nat} (ks : List Nat) (s : LockedState Nat Nat (historyRoot ks) (k+n)) (i v : Nat) (h : (advance s).relation i v) : ks[i]? = some v := by
  rw [advance_locked] at h
  exact h
 theorem locked_replay {n k : Nat} (ks : List Nat) (s : LockedState Nat Nat (historyRoot ks) (k+n)) (p : Pair) : (advance s).relation = historyRoot ks /\ totalCharge (replay p ks) = totalCharge p := by
  exact And.intro (advance_locked s) (replay_charge p ks)
 theorem nuclear_locked {n k : Nat} (ks : List Nat) (s : LockedState Nat Nat (historyRoot ks) (k+n)) (a : Atom) (h : 0 < a.neutrons) : (advance s).relation = historyRoot ks /\ baryons (betaMinus (SignalY.AtomicNuclearBridge.nucleus a)) = mass a := by
  exact And.intro (advance_locked s) (SignalY.AtomicNuclearBridge.beta_mass a h)
#print axioms locked_history
#print axioms locked_replay
#print axioms nuclear_locked
end SignalY.AffineAtomicRecovery