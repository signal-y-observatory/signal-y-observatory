import AuditTernaryInverseMatrix
namespace SignalY.Audit.TernaryRule
open Tracework.RecursiveGrowth

theorem inverse_zero {n : Nat} (p : Rule n) (h : Function.Injective (eval p)) :
    linearInverse p h (zero n) = zero n := by
  apply linear_injective p h
  rw [linear_inverse_right]
  exact (span_zero p.matrix).symm

theorem inverse_add {n : Nat} (p : Rule n) (h : Function.Injective (eval p)) (a b : Space n) :
    linearInverse p h (fun i => a i+b i) =
      fun i => linearInverse p h a i + linearInverse p h b i := by
  have e : displacement (fun i => (0 : Fin 3)-a i) b = (fun i => a i+b i) := by
    funext i
    exact (by decide : ∀ a b : Fin 3, b-(0-a)=a+b) _ _
  have en : linearInverse p h (fun i => (0 : Fin 3)-a i) =
      fun i => (0 : Fin 3)-linearInverse p h a i := by
    have q := inverse_sub p h a (zero n)
    rw [inverse_zero] at q
    exact q
  rw [← e,inverse_sub,en]
  funext i
  exact (by decide : ∀ a b : Fin 3, b-(0-a)=a+b) _ _

theorem inverse_scale {n : Nat} (p : Rule n) (h : Function.Injective (eval p)) (c : Fin 3) (x : Space n) :
    linearInverse p h (fun i => c*x i) = fun i => c*linearInverse p h x i := by
  apply linear_injective p h
  rw [linear_inverse_right]
  funext i
  change c*x i = spanMap p.matrix (fun i => c*linearInverse p h x i) i
  rw [span_scale]
  have e := congrFun (linear_inverse_right p h x) i
  exact (congrArg (fun z : Fin 3 => c*z) e).symm

theorem inverse_sum {n : Nat} (p : Rule n) (h : Function.Injective (eval p)) (k : Nat) (v : Fin k → Space n) :
    linearInverse p h (fun i => sum3 k (fun j => v j i)) =
      fun i => sum3 k (fun j => linearInverse p h (v j) i) := by
  induction k with
  | zero => exact inverse_zero p h
  | succ k ih =>
    change linearInverse p h (fun i => v 0 i+sum3 k (fun j => v j.succ i)) = _
    rw [inverse_add,ih]
    rfl

theorem basis_expansion (n : Nat) (x : Space n) :
    (fun i => sum3 n (fun j => x j*basis j i)) = x := by
  funext i
  have e : (fun j => x j*basis j i) = (fun j => if j=i then x i else 0) := by
    funext j
    by_cases hj : j=i
    · subst j
      simp only [basis,if_pos rfl]
      exact (by decide : ∀ a : Fin 3, a*1=a) _
    · have hi : i≠j := Ne.symm hj
      simp only [basis,if_neg hi,if_neg hj]
      exact (by decide : ∀ a : Fin 3, a*0=0) _
  rw [e,sum_single]

theorem inverse_matrix_eval {n : Nat} (p : Rule n) (h : Function.Injective (eval p)) (x : Space n) :
    linearInverse p h x = spanMap (inverseMatrix p h) x := by
  have e := inverse_sum p h n (fun j i => x j*basis j i)
  rw [basis_expansion] at e
  rw [e]
  funext i
  unfold spanMap inverseMatrix
  apply congrArg (sum3 n)
  funext j
  rw [inverse_scale]
  exact (by decide : ∀ a b : Fin 3, a*b=b*a) _ _

noncomputable def inverseRule {n : Nat} (p : Rule n) (h : Function.Injective (eval p)) : Rule n :=
  ⟨inverseMatrix p h,inverseTranslation p h⟩

theorem inverse_rule_eval {n : Nat} (p : Rule n) (h : Function.Injective (eval p)) (y : Space n) :
    eval (inverseRule p h) y = inverse p h y := by
  rw [inverse_shape]
  have e : displacement p.translation y = (fun i => y i + displacement p.translation (zero n) i) := by
    funext i
    exact (by decide : ∀ a b : Fin 3, b-a=b+(0-a)) _ _
  rw [e,inverse_add]
  funext i
  change spanMap (inverseMatrix p h) y i + inverseTranslation p h i = _
  rw [inverse_translation,← inverse_matrix_eval]

theorem inverse_rule_left {n : Nat} (p : Rule n) (h : Function.Injective (eval p)) (x : Space n) :
    eval (inverseRule p h) (eval p x) = x := by
  rw [inverse_rule_eval,inverse_left]

theorem inverse_rule_right {n : Nat} (p : Rule n) (h : Function.Injective (eval p)) (y : Space n) :
    eval p (eval (inverseRule p h) y) = y := by
  rw [inverse_rule_eval,inverse_right]

theorem inverse_rule_reversible {n : Nat} (p : Rule n) (h : Function.Injective (eval p)) :
    Function.Injective (eval (inverseRule p h)) := by
  intro a b e
  have q := congrArg (eval p) e
  rw [inverse_rule_right,inverse_rule_right] at q
  exact q

#print axioms inverse_matrix_eval
#print axioms inverse_rule_eval
#print axioms inverse_rule_left
#print axioms inverse_rule_right
#print axioms inverse_rule_reversible
end SignalY.Audit.TernaryRule