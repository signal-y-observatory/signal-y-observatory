import AuditTernaryInverseShape
namespace SignalY.Audit.TernaryRule
open Tracework.RecursiveGrowth

theorem inverse_sub {n : Nat} (p : Rule n) (h : Function.Injective (eval p)) (a b : Space n) :
    linearInverse p h (displacement a b) =
      displacement (linearInverse p h a) (linearInverse p h b) := by
  apply linear_injective p h
  rw [linear_inverse_right]
  have e := eval_displacement (linearRule p) (linearInverse p h a) (linearInverse p h b)
  rw [linearRule_eval,linearRule_eval,linear_inverse_right,linear_inverse_right] at e
  exact e

noncomputable def inverseMatrix {n : Nat} (p : Rule n) (h : Function.Injective (eval p)) :
    Fin n → Fin n → Fin 3 := fun i j => linearInverse p h (basis j) i

theorem inverse_column {n : Nat} (p : Rule n) (h : Function.Injective (eval p)) (j : Fin n) :
    linear p (fun i => inverseMatrix p h i j) = basis j :=
  linear_inverse_right p h (basis j)

noncomputable def inverseTranslation {n : Nat} (p : Rule n) (h : Function.Injective (eval p)) :
    Space n := inverse p h (zero n)

theorem inverse_translation {n : Nat} (p : Rule n) (h : Function.Injective (eval p)) :
    inverseTranslation p h = linearInverse p h (displacement p.translation (zero n)) :=
  inverse_shape p h (zero n)

#print axioms inverse_sub
#print axioms inverse_column
#print axioms inverse_translation
end SignalY.Audit.TernaryRule