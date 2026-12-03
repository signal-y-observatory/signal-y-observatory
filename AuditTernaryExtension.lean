import AuditTernaryColumns
namespace SignalY.Audit.TernaryRule
open Tracework.RecursiveGrowth

theorem span_sub {n k : Nat} (v : Fin n → Fin k → Fin 3) (x y : Space k) (i : Fin n) :
    spanMap v (fun j => y j-x j) i = spanMap v y i-spanMap v x i := by
  unfold spanMap
  have h : ∀ m a b : Fin 3, m*(b-a)=m*b-m*a := by decide
  simp only [h]
  exact sum_sub k _ _

def prepend {k : Nat} (a : Fin 3) (x : Space k) : Space (k+1) :=
  fun j => Fin.cases a x j

theorem independent_extend {n k : Nat} (v : Fin n → Fin k → Fin 3) (w : Space n)
    (hv : independent v) :
    independent (extend v w) ↔ ¬ ∃ x : Space k, spanMap v x = w := by
  constructor
  · intro h ⟨x,hx⟩
    have e : spanMap (extend v w) (prepend 1 (zero k)) =
        spanMap (extend v w) (prepend 0 x) := by
      funext i
      rw [extend_eval,extend_eval]
      change w i*1 + spanMap v (zero k) i = w i*0+spanMap v x i
      rw [span_zero,hx]
      exact (by decide : ∀ a : Fin 3, a*1+0=a*0+a) _
    have q : prepend 1 (zero k) = prepend 0 x := h e
    have z := congrFun q 0
    change (1 : Fin 3) = 0 at z
    contradiction
  · intro hw x y e
    have eq (i : Fin n) : w i*x 0 + spanMap v (fun j => x j.succ) i =
        w i*y 0 + spanMap v (fun j => y j.succ) i := by
      have q := congrFun e i
      change spanMap (extend v w) x i = spanMap (extend v w) y i at q
      simpa only [extend_eval] using q
    have head : x 0=y 0 := by
      apply Classical.byContradiction
      intro hn
      have h : ∀ a b w u z : Fin 3, a≠b → w*a+u=w*b+z → w=(a-b)*(z-u) := by decide
      apply hw
      refine ⟨fun j => (x 0-y 0)*(y j.succ-x j.succ), ?_⟩
      funext i
      rw [span_scale,span_sub]
      exact (h _ _ _ _ _ hn (eq i)).symm
    have tail : (fun j : Fin k => x j.succ) = (fun j : Fin k => y j.succ) := by
      apply hv
      funext i
      have q := eq i
      rw [head] at q
      exact (by decide : ∀ a b c : Fin 3, a+b=a+c → b=c) _ _ _ q
    funext j
    refine Fin.cases head (fun i => congrFun tail i) j

#print axioms span_sub
#print axioms independent_extend
end SignalY.Audit.TernaryRule