import AuditTernaryRule
namespace SignalY.Audit.TernaryRule
open Tracework.RecursiveGrowth
theorem sum_sub (n : Nat) (a b : Fin n → Fin 3) :
    sum3 n (fun j => b j-a j) = sum3 n b-sum3 n a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sum3]
    rw [ih]
    exact (by decide : ∀ a b c d : Fin 3, (b-a)+(d-c)=(b+d)-(a+c)) _ _ _ _
def linear {n : Nat} (p : Rule n) (x : Space n) : Space n :=
  fun i => sum3 n (fun j => p.matrix i j * x j)
def displacement {n : Nat} (a b : Space n) : Space n := fun i => b i-a i
theorem eval_displacement {n : Nat} (p : Rule n) (a b : Space n) :
    displacement (eval p a) (eval p b) = linear p (displacement a b) := by
  funext i
  unfold displacement eval linear
  have h : ∀ m x y : Fin 3, m*(y-x)=m*y-m*x := by decide
  simp only [h]
  rw [sum_sub]
  exact (by decide : ∀ a b t : Fin 3, (b+t)-(a+t)=b-a) _ _ _
theorem displacement_zero {n : Nat} (a b : Space n) :
    displacement a b = zero n ↔ a=b := by
  constructor
  · intro h
    funext i
    have e := congrFun h i
    exact (by decide : ∀ a b : Fin 3, b-a=0 → a=b) _ _ e
  · intro h
    subst b
    funext i
    exact (by decide : ∀ a : Fin 3, a-a=0) _
theorem collision_kernel {n : Nat} (p : Rule n) (a b : Space n) :
    eval p a = eval p b ↔ linear p (displacement a b) = zero n := by
  rw [← eval_displacement, displacement_zero]
theorem injective_iff_kernel {n : Nat} (p : Rule n) :
    Function.Injective (eval p) ↔ ∀ r : Space n, linear p r = zero n → r=zero n := by
  constructor
  · intro h r hr
    have e : displacement (zero n) r = r := by
      funext i
      exact (by decide : ∀ a : Fin 3, a-0=a) _
    have q : eval p (zero n) = eval p r :=
      (collision_kernel p _ _).2 (by rw [e,hr])
    exact (h q).symm
  · intro h a b e
    exact (displacement_zero a b).1 (h _ ((collision_kernel p a b).1 e))
#print axioms eval_displacement
#print axioms collision_kernel
#print axioms injective_iff_kernel
end SignalY.Audit.TernaryRule