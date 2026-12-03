import AuditTernaryInverseEval
namespace SignalY.Audit.TernaryRule
open Tracework.RecursiveGrowth

theorem linear_add {n : Nat} (p : Rule n) (a b : Space n) :
    linear p (fun i => a i+b i) = fun i => linear p a i+linear p b i := by
  funext i
  unfold linear
  have hd : ∀ m a b : Fin 3, m*(a+b)=m*a+m*b := by decide
  simp only [hd]
  have hs (k : Nat) (u v : Fin k → Fin 3) :
      sum3 k (fun j => u j+v j)=sum3 k u+sum3 k v := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [sum3]
      rw [ih]
      exact (by decide : ∀ a b c d : Fin 3, (a+b)+(c+d)=(a+c)+(b+d)) _ _ _ _
  exact hs n _ _

theorem linear_sum {n : Nat} (p : Rule n) (k : Nat) (v : Fin k → Space n) :
    linear p (fun i => sum3 k (fun j => v j i)) =
      fun i => sum3 k (fun j => linear p (v j) i) := by
  induction k with
  | zero => exact span_zero p.matrix
  | succ k ih =>
    change linear p (fun i => v 0 i+sum3 k (fun j => v j.succ i)) = _
    rw [linear_add,ih]
    rfl

def composeRule {n : Nat} (p q : Rule n) : Rule n :=
  ⟨fun i j => linear p (fun k => q.matrix k j) i,
   eval p q.translation⟩

theorem compose_linear {n : Nat} (p q : Rule n) (x : Space n) :
    linear (composeRule p q) x = linear p (linear q x) := by
  have e := linear_sum p n (fun j i => x j*q.matrix i j)
  have he : (fun i => sum3 n (fun j => x j*q.matrix i j)) = linear q x := by
    funext i
    unfold linear
    apply congrArg (sum3 n)
    funext j
    exact (by decide : ∀ a b : Fin 3, a*b=b*a) _ _
  rw [he] at e
  rw [e]
  funext i
  unfold linear composeRule
  apply congrArg (sum3 n)
  funext j
  have h := span_scale p.matrix (x j) (fun k => q.matrix k j) i
  exact ((by decide : ∀ a b : Fin 3, a*b=b*a) _ _).trans h.symm

theorem compose_eval {n : Nat} (p q : Rule n) (x : Space n) :
    eval (composeRule p q) x = eval p (eval q x) := by
  have e : eval q x = (fun i => linear q x i+q.translation i) := rfl
  funext i
  change linear (composeRule p q) x i + eval p q.translation i =
    linear p (eval q x) i+p.translation i
  rw [compose_linear,e,linear_add]
  change linear p (linear q x) i + (linear p q.translation i+p.translation i) =
    (linear p (linear q x) i+linear p q.translation i)+p.translation i
  exact (by decide : ∀ a b c : Fin 3, a+(b+c)=(a+b)+c) _ _ _

def identityRule (n : Nat) : Rule n := ⟨fun i j => basis j i,zero n⟩

theorem identity_eval (n : Nat) (x : Space n) : eval (identityRule n) x = x := by
  funext i
  change sum3 n (fun j => basis j i*x j)+0=x i
  have e : (fun j => basis j i*x j) = (fun j => x j*basis j i) := by
    funext j
    exact (by decide : ∀ a b : Fin 3, a*b=b*a) _ _
  rw [e]
  have h := congrFun (basis_expansion n x) i
  rw [h]
  exact (by decide : ∀ a : Fin 3, a+0=a) _

theorem compose_assoc {n : Nat} (p q r : Rule n) :
    composeRule (composeRule p q) r = composeRule p (composeRule q r) := by
  apply unique_rule
  funext x
  simp only [compose_eval]

theorem identity_left {n : Nat} (p : Rule n) : composeRule (identityRule n) p=p := by
  apply unique_rule
  funext x
  rw [compose_eval,identity_eval]

theorem identity_right {n : Nat} (p : Rule n) : composeRule p (identityRule n)=p := by
  apply unique_rule
  funext x
  rw [compose_eval,identity_eval]

theorem compose_reversible {n : Nat} (p q : Rule n)
    (hp : Function.Injective (eval p)) (hq : Function.Injective (eval q)) :
    Function.Injective (eval (composeRule p q)) := by
  intro a b e
  rw [compose_eval,compose_eval] at e
  exact hq (hp e)

theorem inverse_compose_left {n : Nat} (p : Rule n) (h : Function.Injective (eval p)) :
    composeRule (inverseRule p h) p = identityRule n := by
  apply unique_rule
  funext x
  rw [compose_eval,inverse_rule_left,identity_eval]

theorem inverse_compose_right {n : Nat} (p : Rule n) (h : Function.Injective (eval p)) :
    composeRule p (inverseRule p h) = identityRule n := by
  apply unique_rule
  funext x
  rw [compose_eval,inverse_rule_right,identity_eval]

#print axioms compose_eval
#print axioms compose_assoc
#print axioms identity_left
#print axioms identity_right
#print axioms compose_reversible
#print axioms inverse_compose_left
#print axioms inverse_compose_right
end SignalY.Audit.TernaryRule