import AuditTernaryKernel
namespace SignalY.Audit.TernaryRule
open Tracework.RecursiveGrowth

def independent {n k : Nat} (v : Fin n → Fin k → Fin 3) : Prop :=
  Function.Injective (fun x : Space k => fun i => sum3 k (fun j => v i j * x j))

def spanMap {n k : Nat} (v : Fin n → Fin k → Fin 3) (x : Space k) : Space n :=
  fun i => sum3 k (fun j => v i j * x j)

def extend {n k : Nat} (v : Fin n → Fin k → Fin 3) (w : Space n) :
    Fin n → Fin (k+1) → Fin 3 := fun i j => Fin.cases (w i) (v i) j

theorem extend_eval {n k : Nat} (v : Fin n → Fin k → Fin 3) (w : Space n)
    (x : Space (k+1)) (i : Fin n) :
    spanMap (extend v w) x i = w i * x 0 + spanMap v (fun j => x j.succ) i := rfl

theorem span_zero {n k : Nat} (v : Fin n → Fin k → Fin 3) :
    spanMap v (zero k) = zero n := by
  funext i
  unfold spanMap zero
  have h : ∀ a : Fin 3, a*0=0 := by decide
  simp only [h]
  exact sum_zero k

theorem span_scale {n k : Nat} (v : Fin n → Fin k → Fin 3) (c : Fin 3) (x : Space k) (i : Fin n) :
    spanMap v (fun j => c*x j) i = c*spanMap v x i := by
  unfold spanMap
  have hs (k : Nat) (f : Fin k → Fin 3) :
      sum3 k (fun j => c*f j) = c*sum3 k f := by
    induction k with
    | zero => exact (by decide : ∀ c : Fin 3, 0=c*0) c
    | succ k ih =>
      simp only [sum3]
      rw [ih]
      exact (by decide : ∀ c a b : Fin 3, c*a+c*b=c*(a+b)) _ _ _
  have hm : ∀ a b c : Fin 3, a*(b*c)=b*(a*c) := by decide
  simp only [hm (v i _) c]
  exact hs k _

end SignalY.Audit.TernaryRule