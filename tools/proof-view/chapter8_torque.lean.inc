namespace SignalY.ProofView.Chapter8Torque
open SignalY.PhysicsAngularMomentum
open scoped Matrix

def pointA : Vec := 0
noncomputable def pointB : Vec := ![1, 0, 0]
noncomputable def parallel : Vec := ![1, 0, 0]
noncomputable def transverse : Vec := ![0, 1, 0]
noncomputable def torque (A B g : Vec) : Vec := A ⨯₃ g + B ⨯₃ (-g)

theorem fixed_gap : pointB - pointA = ![1, 0, 0] := by
  simp [pointA, pointB]

theorem net_force_both :
    parallel + (-parallel) = 0 ∧ transverse + (-transverse) = 0 :=
  ⟨add_neg_cancel parallel, add_neg_cancel transverse⟩

theorem parallel_torque_zero : torque pointA pointB parallel = 0 := by
  unfold torque
  rw [opposite_force_torque, fixed_gap]
  change -((![1, 0, 0] : Vec) ⨯₃ ![1, 0, 0]) = 0
  rw [cross_self, neg_zero]

theorem transverse_torque : torque pointA pointB transverse = ![0, 0, -1] := by
  funext i
  fin_cases i <;> norm_num [torque, pointA, pointB, transverse, cross_apply]

theorem common_shift_preserves_torque (A B g shift : Vec) :
    torque (A + shift) (B + shift) g = torque A B g := by
  have gap : (B + shift) - (A + shift) = B - A := by abel
  simp only [torque, opposite_force_torque, gap]

theorem net_force_cannot_recover_torque :
    ¬ ∃ read : Vec → Vec, ∀ g, read (g + (-g)) = torque pointA pointB g := by
  rintro ⟨read, h⟩
  have p := h parallel
  have q := h transverse
  rw [net_force_both.1, parallel_torque_zero] at p
  rw [net_force_both.2, transverse_torque] at q
  have third := congrFun (p.symm.trans q) (2 : Fin 3)
  norm_num at third

end SignalY.ProofView.Chapter8Torque

#print axioms SignalY.ProofView.Chapter8Torque.fixed_gap
#print axioms SignalY.ProofView.Chapter8Torque.net_force_both
#print axioms SignalY.ProofView.Chapter8Torque.parallel_torque_zero
#print axioms SignalY.ProofView.Chapter8Torque.transverse_torque
#print axioms SignalY.ProofView.Chapter8Torque.common_shift_preserves_torque
#print axioms SignalY.ProofView.Chapter8Torque.net_force_cannot_recover_torque
#eval "SY_CH8_TORQUE_LIVE_OK"
