import SignalY.AffineSignedResidue
namespace SignalY.AffineHeap
open SignalY.ThreeLatticeSequence

def movement (a b c : Int) : Int := a - b + c
theorem identity_right (a b : Int) : movement a b b = a := by unfold movement; omega
theorem identity_left (a b : Int) : movement b b a = a := by unfold movement; omega
theorem nested (a b c d e : Int) : movement (movement a b c) d e = movement a b (movement c d e) := by unfold movement; omega
theorem recover_roles (a b c : Int) :
    movement (movement a b c) c b = a ∧
    movement a (movement a b c) c = b ∧
    movement b a (movement a b c) = c := by unfold movement; omega
theorem third_specialization (a b : Int) : movement a b a = 2*a-b := by unfold movement; omega
theorem displacement (a b c : Int) : movement a b c - a = c-b := by unfold movement; omega
theorem locked_recovery {A B : Type} {root : Tracework.Rel A B} {n k : Nat}
    (s : LockedState A B root (k+n)) (a b c : Int) :
    (advance s).relation = root ∧ movement (movement a b c) c b = a ∧
    movement a (movement a b c) c = b ∧ movement b a (movement a b c) = c :=
  ⟨advance_locked s, recover_roles a b c⟩
#print axioms locked_recovery
#print axioms nested
#print axioms third_specialization
end SignalY.AffineHeap
