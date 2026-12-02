import SignalY.Solution
namespace SignalY.Adversarial
open SignalY.Recovery
 theorem residue_collision : (0 : Nat) ≠ 3 ∧ 0 % 3 = 3 % 3 := by decide
 theorem projection_collision : truncate 1 1 (decode 2 0) = truncate 1 1 (decode 2 3) := by rw [truncate_decode, truncate_decode]; rfl
 theorem distinct_children : encode 2 (decode 2 0) ≠ encode 2 (decode 2 3) := by decide
 theorem single_observation_collision : tetra 0 0 0 = tetra 0 1 0 ∧ (0 : Fin 3) ≠ 1 := by decide
 theorem distinct_second_observation : tetra 0 0 1 ≠ tetra 0 1 1 := by decide
end SignalY.Adversarial