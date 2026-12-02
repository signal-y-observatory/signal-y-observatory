import SignalY.AffineObservationNest
namespace SignalY.AffineLinearCarrier
open SignalY.AffineHeap
abbrev Carrier (n : Nat) := Fin n → Int
def move {n : Nat} (a b c : Carrier n) : Carrier n := fun i => movement (a i) (b i) (c i)
def displacement {n : Nat} (a b : Carrier n) : Carrier n := fun i => b i - a i
def zero (n : Nat) : Carrier n := fun _ => 0
def Preserves {n m : Nat} (f : Carrier n → Carrier m) : Prop :=
  ∀ a b c, f (move a b c) = move (f a) (f b) (f c)
theorem recover_roles {n : Nat} (a b c : Carrier n) :
    move (move a b c) c b = a ∧ move a (move a b c) c = b ∧ move b a (move a b c) = c := by
  constructor
  · funext i; exact (SignalY.AffineHeap.recover_roles (a i) (b i) (c i)).1
  · constructor
    · funext i; exact (SignalY.AffineHeap.recover_roles (a i) (b i) (c i)).2.1
    · funext i; exact (SignalY.AffineHeap.recover_roles (a i) (b i) (c i)).2.2
theorem observed_displacement {n m : Nat} (f : Carrier n → Carrier m) (hf : Preserves f) (a b : Carrier n) :
    displacement (f (zero n)) (f (displacement a b)) = displacement (f a) (f b) := by
  have h : move b a (zero n) = displacement a b := by
    funext i
    simp [move, movement, zero, displacement]
  have e := hf b a (zero n)
  rw [h] at e
  funext i
  have ei := congrFun e i
  change f (displacement a b) i = movement (f b i) (f a i) (f (zero n) i) at ei
  unfold movement at ei
  change f (displacement a b) i - f (zero n) i = f b i - f a i
  omega
theorem fiber_kernel {n m : Nat} (f : Carrier n → Carrier m) (hf : Preserves f) (a b : Carrier n) :
    f a = f b ↔ f (displacement a b) = f (zero n) := by
  have e := observed_displacement f hf a b
  constructor
  · intro h
    funext i
    have ei := congrFun e i
    change f (displacement a b) i - f (zero n) i = f b i - f a i at ei
    have hi := congrFun h i
    omega
  · intro h
    funext i
    have ei := congrFun e i
    change f (displacement a b) i - f (zero n) i = f b i - f a i at ei
    have hi := congrFun h i
    omega
theorem exact_iff_trivial_kernel {n m : Nat} (f : Carrier n → Carrier m) (hf : Preserves f) :
    Function.Injective f ↔ ∀ v, f v = f (zero n) → v = zero n := by
  constructor
  · intro h v hv
    exact h hv
  · intro h a b hab
    have e := h (displacement a b) ((fiber_kernel f hf a b).1 hab)
    funext i
    have ei := congrFun e i
    change b i - a i = 0 at ei
    omega
#print axioms recover_roles
#print axioms observed_displacement
#print axioms fiber_kernel
#print axioms exact_iff_trivial_kernel
end SignalY.AffineLinearCarrier
