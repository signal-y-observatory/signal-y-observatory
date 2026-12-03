import SignalY.Coordinates
import SignalY.ExactSubset
import SignalY.ResidueCylinder
namespace SignalY.Audit.BehaviorLattices
open SignalY.Recovery
open Tracework.ResidueGrowth

theorem residue_pullback {n k : Nat} (S : Nat → Prop) (w : Word (k+n)) :
    cylinder n S (encode (k+n) w) ↔ S (encode n (truncate n k w)) := by
  unfold cylinder
  rw [connected_parent]

theorem residue_meet {n k : Nat} (S T : Nat → Prop) (w : Word (k+n)) :
    cylinder n (Growth.meet S T) (encode (k+n) w) ↔
      S (encode n (truncate n k w)) ∧ T (encode n (truncate n k w)) := by
  exact residue_pullback (Growth.meet S T) w

theorem residue_join {n k : Nat} (S T : Nat → Prop) (w : Word (k+n)) :
    cylinder n (Growth.join S T) (encode (k+n) w) ↔
      S (encode n (truncate n k w)) ∨ T (encode n (truncate n k w)) := by
  exact residue_pullback (Growth.join S T) w

#print axioms residue_pullback
#print axioms residue_meet
#print axioms residue_join
end SignalY.Audit.BehaviorLattices