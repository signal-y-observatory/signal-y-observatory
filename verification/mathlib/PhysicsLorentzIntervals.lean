import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fin.VecNotation
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! PDF §8.3 (PDF p. 340, printed p. 264). Coordinate 0 is ct.
The Minkowski metric is supplied, not inferred from the affine relation. -/
namespace SignalY.PhysicsLorentzIntervals

open Matrix

abbrev Event := Fin 4 → ℝ
abbrev Frame := Matrix (Fin 4) (Fin 4) ℝ

def eta : Frame := Matrix.diagonal ![1, -1, -1, -1]

noncomputable def interval (r : Event) : ℝ := r ⬝ᵥ (eta *ᵥ r)

noncomputable def frame (L : Frame) (a X : Event) : Event := L *ᵥ X + a

theorem interval_coordinates (r : Event) :
    interval r = r 0 ^ 2 - (r 1 ^ 2 + r 2 ^ 2 + r 3 ^ 2) := by
  simp [interval, eta, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_succ]
  ring

theorem eta_squared : eta * eta = 1 := by
  unfold eta
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  fin_cases i <;> norm_num

theorem frame_displacement (L : Frame) (a A B : Event) :
    frame L a B - frame L a A = L *ᵥ (B - A) := by
  rw [Matrix.mulVec_sub]
  unfold frame
  abel

theorem interval_preserved {L : Frame} (h : Lᵀ * eta * L = eta) (r : Event) :
    interval (L *ᵥ r) = interval r := by
  unfold interval
  calc
    (L *ᵥ r) ⬝ᵥ (eta *ᵥ (L *ᵥ r)) =
        (eta *ᵥ (L *ᵥ r)) ⬝ᵥ (L *ᵥ r) := dotProduct_comm _ _
    _ = r ⬝ᵥ (Lᵀ *ᵥ (eta *ᵥ (L *ᵥ r))) :=
      (Matrix.dotProduct_transpose_mulVec L r _).symm
    _ = r ⬝ᵥ (eta *ᵥ r) := by
      simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, h]

theorem recover_displacement {L : Frame} (h : Lᵀ * eta * L = eta) (r : Event) :
    (eta * Lᵀ * eta) *ᵥ (L *ᵥ r) = r := by
  have undo : (eta * Lᵀ * eta) * L = 1 := by
    calc
      _ = eta * (Lᵀ * eta * L) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h, eta_squared]
  rw [Matrix.mulVec_mulVec, undo, Matrix.one_mulVec]

theorem recover_event {L : Frame} (h : Lᵀ * eta * L = eta) (a X : Event) :
    (eta * Lᵀ * eta) *ᵥ (frame L a X - a) = X := by
  have held : frame L a X - a = L *ᵥ X := by unfold frame; abel
  rw [held, recover_displacement h]

theorem nonzero_null : ∃ r : Event, r ≠ 0 ∧ interval r = 0 := by
  refine ⟨![1, 1, 0, 0], ?_, ?_⟩
  · intro eq
    have time := congrFun eq (0 : Fin 4)
    norm_num at time
  · norm_num [interval_coordinates]

/-- The interval by itself cannot identify a time orientation. -/
theorem future_and_past_null_share_interval :
    ∃ r s : Event, 0 < r 0 ∧ s 0 < 0 ∧ interval r = 0 ∧ interval s = 0 := by
  refine ⟨![1, 1, 0, 0], ![-1, -1, 0, 0], ?_⟩
  norm_num [interval_coordinates]

end SignalY.PhysicsLorentzIntervals

#print axioms SignalY.PhysicsLorentzIntervals.interval_coordinates
#print axioms SignalY.PhysicsLorentzIntervals.eta_squared
#print axioms SignalY.PhysicsLorentzIntervals.frame_displacement
#print axioms SignalY.PhysicsLorentzIntervals.interval_preserved
#print axioms SignalY.PhysicsLorentzIntervals.recover_displacement
#print axioms SignalY.PhysicsLorentzIntervals.recover_event
#print axioms SignalY.PhysicsLorentzIntervals.nonzero_null
#print axioms SignalY.PhysicsLorentzIntervals.future_and_past_null_share_interval
