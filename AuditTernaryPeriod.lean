import AuditTernaryIteration
namespace SignalY.Audit.TernaryRule
open Tracework.RecursiveGrowth
theorem iterate_add {n : Nat} (p : Rule n) (i s : Nat) (a : Space n) :
    iterateEval p (i+s) a = iterateEval p s (iterateEval p i a) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    change eval p (iterateEval p (i+s) a) = eval p (iterateEval p s (iterateEval p i a))
    rw [ih]
theorem orbit_collision {n : Nat} (p : Rule n) (a : Space n) :
    ∃ i j : Nat, i<j ∧ j≤3^n ∧ iterateEval p i a=iterateEval p j a := by
  apply Classical.byContradiction
  intro hn
  let f : Fin (3^n+1) → Space n := fun i => iterateEval p i.val a
  have hi : Function.Injective f := by
    intro i j e
    apply Fin.ext
    apply Classical.byContradiction
    intro hne
    have hlt : i.val<j.val ∨ j.val<i.val := by omega
    rcases hlt with hlt|hlt
    · exact hn ⟨i.val,j.val,hlt,by omega,e⟩
    · exact hn ⟨j.val,i.val,hlt,by omega,e.symm⟩
  have hd := ofFn_distinct f hi
  have hs : List.ofFn f ⊆ ambientList n := fun x _ => ambient_exact n x
  have hlen := List.Nodup.length_le_of_subset hd hs
  have hambient : (ambientList n).length=3^n := List.length_ofFn
  rw [List.length_ofFn,hambient] at hlen
  omega
theorem eventual_period {n : Nat} (p : Rule n) (a : Space n) :
    ∃ mu lam : Nat, 0<lam ∧ mu+lam≤3^n ∧
      ∀ s : Nat, iterateEval p (mu+s+lam) a=iterateEval p (mu+s) a := by
  obtain ⟨i,j,hij,hj,e⟩ := orbit_collision p a
  refine ⟨i,j-i,by omega,by omega,?_⟩
  intro s
  have h : i+s+(j-i)=j+s := by omega
  rw [h,iterate_add,iterate_add,e]
theorem reversible_period {n : Nat} (p : Rule n) (hp : Function.Injective (eval p)) (a : Space n) :
    ∃ lam : Nat, 0<lam ∧ lam≤3^n ∧ ∀ s : Nat,
      iterateEval p (s+lam) a=iterateEval p s a := by
  obtain ⟨i,j,hij,hj,e⟩ := orbit_collision p a
  let lam := j-i
  have h : j=lam+i := by dsimp [lam]; omega
  rw [h,iterate_add] at e
  have er : a=iterateEval p lam a := iterate_reversible p hp i e
  refine ⟨lam,by dsimp [lam]; omega,by dsimp [lam]; omega,?_⟩
  intro s
  rw [Nat.add_comm,iterate_add,← er]
#print axioms orbit_collision
#print axioms eventual_period
#print axioms reversible_period
end SignalY.Audit.TernaryRule