import AuditOccurrenceBinary
namespace SignalY.Audit.Occurrence

def anchor (a r : Int) (j : Nat) : Int := a + (j : Int)*r

theorem anchor_difference (a r : Int) (i j : Nat) :
    anchor a r j-anchor a r i=((j : Int)-(i : Int))*r := by
  simp only [anchor, Int.sub_mul]
  omega

theorem anchor_injective (a r : Int) (hr : r≠0) :
    Function.Injective (anchor a r) := by
  intro i j h
  have e := anchor_difference a r i j
  rw [h,Int.sub_self] at e
  have z := Int.mul_eq_zero.mp e.symm
  rcases z with z|z
  · omega
  · exact False.elim (hr z)

theorem anchor_zero (a : Int) (j : Nat) :
    anchor a 0 j=a := by simp [anchor]

def residue (a r : Int) (j : Nat) : Int := anchor a r j % 3

theorem residue_period (a r : Int) (j : Nat) :
    residue a r (j+3)=residue a r j := by
  simp only [residue,anchor,Int.natCast_add,Int.add_mul]
  omega

theorem residue_range (a r : Int) (j : Nat) :
    0≤residue a r j ∧ residue a r j<3 := by
  simp only [residue]
  omega

theorem residue_collision (a r : Int) (i j : Nat) :
    residue a r i=residue a r j ↔ ((j : Int)-(i : Int))*r % 3=0 := by
  have h := anchor_difference a r i j
  simp only [residue]
  omega

theorem residue_not_anchor :
    residue 0 1 0=residue 0 1 3 ∧ anchor 0 1 0≠anchor 0 1 3 := by decide

#print axioms anchor_difference
#print axioms anchor_injective
#print axioms residue_period
#print axioms residue_collision
#print axioms residue_not_anchor
end SignalY.Audit.Occurrence