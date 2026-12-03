import AuditTernaryOrbitAdmission
namespace SignalY.Audit.TernaryRule
open Tracework.RecursiveGrowth

def translationSum {n : Nat} (p : Rule n) (k : Nat) : Space n :=
  fun i => sum3 k (fun j => iterateLinear p j.val p.translation i)

theorem translation_sum_step {n : Nat} (p : Rule n) (k : Nat) :
    translationSum p (k+1) = fun i => linear p (translationSum p k) i + p.translation i := by
  have e := linear_sum p k (fun j => iterateLinear p j.val p.translation)
  funext i
  change p.translation i + sum3 k (fun j => iterateLinear p (j.val+1) p.translation i) =
    linear p (translationSum p k) i + p.translation i
  have he := congrFun e i
  change linear p (translationSum p k) i =
    sum3 k (fun j => iterateLinear p (j.val+1) p.translation i) at he
  rw [he]
  exact (by decide : ∀ a b : Fin 3, a+b=b+a) _ _

theorem translation_sum_exact {n : Nat} (p : Rule n) (k : Nat) :
    accumulatedTranslation p k = translationSum p k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (fun i => linear p (accumulatedTranslation p k) i+p.translation i) = _
    rw [ih,translation_sum_step]

theorem iterate_closed_form {n : Nat} (p : Rule n) (k : Nat) (a : Space n) :
    iterateEval p k a =
      fun i => iterateLinear p k a i + sum3 k (fun j => iterateLinear p j.val p.translation i) := by
  rw [iterate_affine,translation_sum_exact]
  rfl

theorem translation_origin {n : Nat} (p : Rule n) (k : Nat) :
    iterateEval p k (zero n) = translationSum p k := by
  have hz : iterateLinear p k (zero n)=zero n := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change linear p (iterateLinear p k (zero n))=zero n
      rw [ih]
      exact span_zero p.matrix
  rw [iterate_affine,hz,translation_sum_exact]
  funext i
  exact (by decide : ∀ a : Fin 3, 0+a=a) _

#print axioms translation_sum_step
#print axioms translation_sum_exact
#print axioms iterate_closed_form
#print axioms translation_origin
end SignalY.Audit.TernaryRule