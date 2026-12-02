import SignalY.AffineLinearCarrier
namespace SignalY.AffineLinearReconstruction
open SignalY.AffineLinearCarrier

def LeftInverse {n m : Nat} (f : Carrier n → Carrier m) (g : Carrier m → Carrier n) : Prop :=
  ∀ x, g (f x) = x

theorem left_inverse_exact {n m : Nat} (f : Carrier n → Carrier m) (g : Carrier m → Carrier n)
    (h : LeftInverse f g) : Function.Injective f := by
  intro a b e
  exact (h a).symm.trans ((congrArg g e).trans (h b))

theorem inverse_displacement {n m : Nat} (f : Carrier n → Carrier m) (g : Carrier m → Carrier n)
    (hf : Preserves f) (hg : Preserves g) (h : LeftInverse f g) (a b : Carrier n) :
    displacement (g (f a)) (g (f b)) = displacement a b ∧
    displacement (f (zero n)) (f (displacement a b)) = displacement (f a) (f b) := by
  exact ⟨by rw [h a, h b], observed_displacement f hf a b⟩

theorem nullspace_obstruction {n m : Nat} (f : Carrier n → Carrier m)
    (v : Carrier n) (hv : v ≠ zero n) (hk : f v = f (zero n)) :
    ¬ Function.Injective f := by
  intro hi
  exact hv (hi hk)

theorem composed_inverse {n m k : Nat}
    (f : Carrier n → Carrier m) (g : Carrier m → Carrier n)
    (p : Carrier m → Carrier k) (q : Carrier k → Carrier m)
    (h : LeftInverse f g) (hp : LeftInverse p q) :
    LeftInverse (fun x => p (f x)) (fun z => g (q z)) := by
  intro x
  change g (q (p (f x))) = x
  rw [hp (f x), h x]

theorem inverse_preserves_on_image {n m : Nat} (f : Carrier n → Carrier m) (g : Carrier m → Carrier n)
    (hf : Preserves f) (h : LeftInverse f g) (a b c : Carrier n) :
    g (move (f a) (f b) (f c)) = move a b c := by
  rw [← hf a b c, h (move a b c)]

#print axioms left_inverse_exact
#print axioms inverse_displacement
#print axioms nullspace_obstruction
#print axioms composed_inverse
#print axioms inverse_preserves_on_image
end SignalY.AffineLinearReconstruction
