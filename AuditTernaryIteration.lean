import AuditTernaryGroup
namespace SignalY.Audit.TernaryRule
open Tracework.RecursiveGrowth
def iterateEval {n : Nat} (p : Rule n) : Nat → Space n → Space n
  | 0,x => x
  | k+1,x => eval p (iterateEval p k x)
def iterateLinear {n : Nat} (p : Rule n) : Nat → Space n → Space n
  | 0,x => x
  | k+1,x => linear p (iterateLinear p k x)
def accumulatedTranslation {n : Nat} (p : Rule n) : Nat → Space n
  | 0 => zero n
  | k+1 => fun i => linear p (accumulatedTranslation p k) i+p.translation i
theorem iterate_affine {n : Nat} (p : Rule n) (k : Nat) (x : Space n) :
    iterateEval p k x = fun i => iterateLinear p k x i + accumulatedTranslation p k i := by
  induction k with
  | zero =>
    funext i
    exact (by decide : ∀ a : Fin 3, a=a+0) _
  | succ k ih =>
    change eval p (iterateEval p k x) = _
    rw [ih]
    funext i
    change linear p (fun i => iterateLinear p k x i+accumulatedTranslation p k i) i+p.translation i =
      linear p (iterateLinear p k x) i+(linear p (accumulatedTranslation p k) i+p.translation i)
    rw [linear_add]
    exact (by decide : ∀ a b c : Fin 3, (a+b)+c=a+(b+c)) _ _ _
theorem iterate_displacement {n : Nat} (p : Rule n) (k : Nat) (a b : Space n) :
    displacement (iterateEval p k a) (iterateEval p k b) =
      iterateLinear p k (displacement a b) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change displacement (eval p (iterateEval p k a)) (eval p (iterateEval p k b)) = _
    rw [eval_displacement,ih]
    rfl
def powerRule {n : Nat} (p : Rule n) : Nat → Rule n
  | 0 => identityRule n
  | k+1 => composeRule p (powerRule p k)
theorem power_eval {n : Nat} (p : Rule n) (k : Nat) (x : Space n) :
    eval (powerRule p k) x = iterateEval p k x := by
  induction k with
  | zero => exact identity_eval n x
  | succ k ih =>
    change eval (composeRule p (powerRule p k)) x = _
    rw [compose_eval,ih]
    rfl
theorem power_linear {n : Nat} (p : Rule n) (k : Nat) (x : Space n) :
    linear (powerRule p k) x = iterateLinear p k x := by
  induction k with
  | zero =>
    have e := identity_eval n x
    funext i
    have q := congrFun e i
    change linear (identityRule n) x i+0=x i at q
    exact ((by decide : ∀ a : Fin 3, a+0=a) _).symm.trans q
  | succ k ih =>
    change linear (composeRule p (powerRule p k)) x = _
    rw [compose_linear,ih]
    rfl
theorem iterate_reversible {n : Nat} (p : Rule n) (h : Function.Injective (eval p)) (k : Nat) :
    Function.Injective (iterateEval p k) := by
  induction k with
  | zero => intro a b e; exact e
  | succ k ih => intro a b e; exact ih (h e)
#print axioms iterate_affine
#print axioms iterate_displacement
#print axioms power_eval
#print axioms power_linear
#print axioms iterate_reversible
end SignalY.Audit.TernaryRule