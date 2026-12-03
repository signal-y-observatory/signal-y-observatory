import AuditTernaryInverse
namespace SignalY.Audit.TernaryRule
open Tracework.RecursiveGrowth
def linearRule {n : Nat} (p : Rule n) : Rule n := ⟨p.matrix,zero n⟩
theorem linearRule_eval {n : Nat} (p : Rule n) (x : Space n) :
    eval (linearRule p) x = linear p x := by
  funext i
  change linear p x i + 0 = linear p x i
  exact (by decide : ∀ a : Fin 3, a+0=a) _
theorem linear_injective {n : Nat} (p : Rule n) (h : Function.Injective (eval p)) :
    Function.Injective (linear p) := (matrix_independent_iff p).2 h
noncomputable def linearInverse {n : Nat} (p : Rule n) (h : Function.Injective (eval p)) :
    Space n → Space n := fun y => Classical.choose (finite_surjective (linear p) (linear_injective p h) y)
theorem linear_inverse_right {n : Nat} (p : Rule n) (h : Function.Injective (eval p)) (y : Space n) :
    linear p (linearInverse p h y) = y :=
  Classical.choose_spec (finite_surjective (linear p) (linear_injective p h) y)
theorem linear_inverse_left {n : Nat} (p : Rule n) (h : Function.Injective (eval p)) (x : Space n) :
    linearInverse p h (linear p x) = x :=
  linear_injective p h (linear_inverse_right p h (linear p x))
theorem inverse_shape {n : Nat} (p : Rule n) (h : Function.Injective (eval p)) (y : Space n) :
    inverse p h y = linearInverse p h (displacement p.translation y) := by
  apply h
  rw [inverse_right]
  funext i
  change y i = linear p (linearInverse p h (displacement p.translation y)) i + p.translation i
  rw [linear_inverse_right]
  exact (by decide : ∀ a b : Fin 3, b=(b-a)+a) _ _
theorem backward_displacement {n : Nat} (p : Rule n) (h : Function.Injective (eval p)) (a b : Space n) :
    linearInverse p h (displacement (eval p a) (eval p b)) = displacement a b := by
  rw [eval_displacement,linear_inverse_left]
#print axioms inverse_shape
#print axioms backward_displacement
end SignalY.Audit.TernaryRule