import SignalY.AffineGeneralHeap
namespace SignalY.SetspaceRecovery
open SignalY.AffineGeneralHeap
abbrev State := Int × Int
def carrier : Carrier State where
  add a b := (a.1 + b.1, a.2 + b.2)
  neg a := (-a.1, -a.2)
  zero := (0, 0)
  assoc := by intros; apply Prod.ext <;> simp [Int.add_assoc]
  comm := by intros; apply Prod.ext <;> simp [Int.add_comm]
  rightZero := by intros; apply Prod.ext <;> simp
  rightInv := by intros; apply Prod.ext <;> simp [Int.add_right_neg]
def phase (a : State) : Int := a.1 + a.2 - 1
def step (a : State) (h : Int) : State :=
  if a.1 = h then (a.1, a.2 + 1) else (a.1 + 1, a.2)
theorem phase_step (a : State) (h : Int) :
    phase (step a h) = phase a + 1 := by
  unfold phase step
  split <;> simp <;> omega
theorem affine_step (a : State) (h : Int) :
    movement carrier (step a h) a a = step a h :=
  identity_right carrier (step a h) a
theorem backward_step (a : State) (h : Int) :
    movement carrier (step a h) (step a h) a = a :=
  identity_left carrier a (step a h)
theorem depth_recovery (a : State) : a.2 = phase a - a.1 + 1 := by
  unfold phase
  omega
theorem phase_affine (a b c : State) :
    phase (movement carrier a b c) = phase a - phase b + phase c := by
  unfold phase movement carrier
  simp
  omega
#print axioms phase_step
#print axioms affine_step
#print axioms backward_step
#print axioms depth_recovery
#print axioms phase_affine
end SignalY.SetspaceRecovery
