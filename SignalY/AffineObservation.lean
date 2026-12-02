import SignalY.AffineHeap
namespace SignalY.AffineObservation
open SignalY.AffineHeap
def Preserves (f : Int → Int) : Prop := ∀ a b c, f (movement a b c) = movement (f a) (f b) (f c)
def fiber (f : Int → Int) (x y : Int) : Prop := f x = f y
theorem fiber_displacement (f : Int → Int) (h : Preserves f) (x y : Int) :
    fiber f x y ↔ f (x-y) = f 0 := by
  have e := h x y 0
  unfold movement at e
  simp at e
  unfold fiber
  omega
theorem exact_iff (f : Int → Int) : (∀ x y, fiber f x y → x=y) ↔ Function.Injective f := by
  rfl
theorem affine_scalar (m t : Int) : Preserves (fun x => m*x+t) := by
  intro a b c
  unfold movement
  simp only [Int.mul_add, Int.mul_sub]
  omega
theorem zero_observation_loss (t : Int) : fiber (fun _ => t) 0 1 ∧ (0 : Int) ≠ 1 := by
  exact ⟨rfl, by decide⟩
#print axioms fiber_displacement
#print axioms affine_scalar
#print axioms exact_iff
end SignalY.AffineObservation
