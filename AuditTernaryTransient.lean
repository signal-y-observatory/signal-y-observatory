import AuditTernaryStableImage
namespace SignalY.Audit.TernaryRule
open Tracework.RecursiveGrowth

theorem stable_iterate {n : Nat} (p : Rule n) (k : Nat) (x : Space n)
    (hx : stableImage p x) : stableImage p (iterateEval p k x) := by
  induction k with
  | zero => exact hx
  | succ k ih => exact stable_forward p _ ih

theorem stable_iterate_injective {n : Nat} (p : Rule n) (k : Nat) (a b : Space n)
    (ha : stableImage p a) (hb : stableImage p b)
    (e : iterateEval p k a = iterateEval p k b) : a=b := by
  induction k with
  | zero => exact e
  | succ k ih =>
    apply ih
    exact stable_injective p _ _ (stable_iterate p k a ha)
      (stable_iterate p k b hb) e

theorem stable_period {n : Nat} (p : Rule n) (x : Space n)
    (hx : stableImage p x) :
    ∃ lam : Nat, 0<lam ∧ lam≤3^n ∧ iterateEval p lam x=x := by
  obtain ⟨i,j,hij,hj,e⟩ := orbit_collision p x
  let lam := j-i
  have h : j=lam+i := by dsimp [lam]; omega
  rw [h,iterate_add] at e
  have er := stable_iterate_injective p i x (iterateEval p lam x)
    hx (stable_iterate p lam x hx) e
  exact ⟨lam,by dsimp [lam]; omega,by dsimp [lam]; omega,er.symm⟩

theorem dimension_period {n : Nat} (p : Rule n) (a : Space n) :
    ∃ lam : Nat, 0<lam ∧ lam≤3^n ∧
      ∀ s : Nat, iterateEval p (n+s+lam) a=iterateEval p (n+s) a := by
  have hs : stableImage p (iterateEval p n a) := ⟨a,rfl⟩
  obtain ⟨lam,hl,hb,e⟩ := stable_period p _ hs
  refine ⟨lam,hl,hb,?_⟩
  intro s
  have he : n+s+lam=n+lam+s := by omega
  rw [he,iterate_add p (n+lam) s,iterate_add p n lam,e,iterate_add p n s]

theorem dimension_transient {n : Nat} (p : Rule n) (a : Space n) :
    ∃ mu lam : Nat, mu≤n ∧ 0<lam ∧ lam≤3^n ∧
      ∀ s : Nat, iterateEval p (mu+s+lam) a=iterateEval p (mu+s) a := by
  obtain ⟨lam,hl,hb,e⟩ := dimension_period p a
  exact ⟨n,lam,by omega,hl,hb,e⟩

#print axioms stable_iterate_injective
#print axioms stable_period
#print axioms dimension_period
#print axioms dimension_transient
end SignalY.Audit.TernaryRule