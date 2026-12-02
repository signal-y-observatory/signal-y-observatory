import SignalY.AffineObservation
namespace SignalY.AffineObservationNest
open SignalY.AffineObservation
open SignalY.AffineHeap
open SignalY.ThreeLatticeSequence
theorem composed (f g : Int → Int) (hf : Preserves f) (hg : Preserves g) :
    Preserves (fun x => g (f x)) := by
  intro a b c
  change g (f (movement a b c)) = movement (g (f a)) (g (f b)) (g (f c))
  rw [hf a b c, hg (f a) (f b) (f c)]
theorem fiber_nested (f g : Int → Int) (x y : Int) :
    fiber f x y → fiber (fun z => g (f z)) x y := by
  intro h
  exact congrArg g h
theorem fiber_reflected (f g : Int → Int) (hg : Function.Injective g) (x y : Int) :
    fiber (fun z => g (f z)) x y ↔ fiber f x y := by
  exact ⟨fun h => hg h, fiber_nested f g x y⟩
theorem joint_exact (f g : Int → Int)
    (h : ∀ x y, fiber f x y → fiber g x y → x=y) :
    Function.Injective (fun x => (f x,g x)) := by
  intro x y e
  exact h x y (congrArg Prod.fst e) (congrArg Prod.snd e)
theorem displacement_recovery (f : Int → Int) (hf : Preserves f) (a b : Int) :
    f (b-a) - f 0 = f b - f a := by
  have e := hf b a 0
  unfold movement at e
  simp at e
  omega
theorem locked_displacement {A B : Type} {root : Tracework.Rel A B} {n k : Nat}
    (s : LockedState A B root (k+n)) (f : Int → Int) (hf : Preserves f) (a b : Int) :
    (advance s).relation = root ∧ f (b-a) - f 0 = f b - f a :=
  ⟨advance_locked s, displacement_recovery f hf a b⟩
#print axioms composed
#print axioms fiber_reflected
#print axioms joint_exact
#print axioms locked_displacement
end SignalY.AffineObservationNest
