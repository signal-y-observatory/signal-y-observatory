import SignalY.AffineHeap
namespace SignalY.AffineGeneralHeap
structure Carrier (G : Type) where
  add : G → G → G
  neg : G → G
  zero : G
  assoc : ∀ a b c, add (add a b) c = add a (add b c)
  comm : ∀ a b, add a b = add b a
  rightZero : ∀ a, add a zero = a
  rightInv : ∀ a, add a (neg a) = zero

def movement {G : Type} (g : Carrier G) (a b c : G) :=
  g.add (g.add a (g.neg b)) c

theorem identity_right {G : Type} (g : Carrier G) (a b : G) :
    movement g a b b = a := by
  unfold movement
  rw [g.assoc, g.comm (g.neg b) b, g.rightInv, g.rightZero]

theorem identity_left {G : Type} (g : Carrier G) (a b : G) :
    movement g b b a = a := by
  unfold movement
  rw [g.rightInv, g.comm g.zero a, g.rightZero]

theorem nested {G : Type} (g : Carrier G) (a b c d e : G) :
    movement g (movement g a b c) d e = movement g a b (movement g c d e) := by
  unfold movement
  simp only [g.assoc]

theorem symmetry {G : Type} (g : Carrier G) (a b c : G) :
    movement g a b c = movement g c b a := by
  unfold movement
  rw [g.comm (g.add a (g.neg b)) c, g.assoc, g.comm a (g.neg b), ← g.assoc]

theorem recover_first {G : Type} (g : Carrier G) (a b c : G) :
    movement g (movement g a b c) c b = a := by
  rw [nested, identity_left, identity_right]

theorem recover_last {G : Type} (g : Carrier G) (a b c : G) :
    movement g b a (movement g a b c) = c := by
  rw [← nested, identity_right, identity_left]

def integerCarrier : Carrier Int :=
  ⟨Int.add, Int.neg, 0, Int.add_assoc, Int.add_comm, Int.add_zero, Int.add_right_neg⟩

theorem integer_specialization (a b c : Int) :
    movement integerCarrier a b c = SignalY.AffineHeap.movement a b c := by
  rfl

#print axioms nested
#print axioms recover_first
#print axioms recover_last
#print axioms integer_specialization
end SignalY.AffineGeneralHeap
