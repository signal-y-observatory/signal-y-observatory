import PhysicsLorentzIntervals
import Mathlib.LinearAlgebra.Matrix.Notation

open scoped Matrix
namespace SignalY.PhysicsFrameInvariant
open PhysicsLorentzIntervals

theorem translation_keeps_difference (a A B : Event) :
    frame (1 : Frame) a B - frame 1 a A = B - A := by
  rw [frame_displacement, Matrix.one_mulVec]

theorem lorentz_keeps_interval {L : Frame} (h : Lᵀ * eta * L = eta) (a A B : Event) :
    interval (frame L a B - frame L a A) = interval (B - A) := by
  rw [frame_displacement, interval_preserved h]

noncomputable def boost : Frame :=
  !![5/4, -3/4, 0, 0; -3/4, 5/4, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

def sourceDifference : Event := ![0, 1, 0, 0]
noncomputable def changedDifference : Event := ![-3/4, 5/4, 0, 0]

theorem boost_is_lorentz : boostᵀ * eta * boost = eta := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [boost, eta, Matrix.mul_apply, Fin.sum_univ_succ]

theorem boost_changes_coordinates : boost *ᵥ sourceDifference = changedDifference := by
  funext i
  fin_cases i <;> norm_num [boost, sourceDifference, changedDifference,
    Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

theorem difference_changes_interval_stays :
    boost *ᵥ sourceDifference ≠ sourceDifference ∧
      interval (boost *ᵥ sourceDifference) = interval sourceDifference ∧
      interval sourceDifference = -1 := by
  refine ⟨?_, interval_preserved boost_is_lorentz sourceDifference, ?_⟩
  · intro he
    rw [boost_changes_coordinates] at he
    have ht := congrFun he (0 : Fin 4)
    norm_num [changedDifference, sourceDifference] at ht
  · norm_num [interval_coordinates, sourceDifference]

end SignalY.PhysicsFrameInvariant
#print axioms SignalY.PhysicsFrameInvariant.translation_keeps_difference
#print axioms SignalY.PhysicsFrameInvariant.lorentz_keeps_interval
#print axioms SignalY.PhysicsFrameInvariant.boost_is_lorentz
#print axioms SignalY.PhysicsFrameInvariant.boost_changes_coordinates
#print axioms SignalY.PhysicsFrameInvariant.difference_changes_interval_stays
