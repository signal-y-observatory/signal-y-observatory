import AuditTernaryGroup
namespace SignalY.Audit.TernaryOrbit
def step (m t x : Fin 3) : Fin 3 := m*x+t
def iterate (m t : Fin 3) : Nat → Fin 3 → Fin 3
  | 0,x => x
  | k+1,x => step m t (iterate m t k x)
theorem constant (t x : Fin 3) : step 0 t x=t := by decide +revert
theorem constant_fixed (t : Fin 3) : step 0 t t=t := by decide +revert
theorem identity (x : Fin 3) : step 1 0 x=x := by decide +revert
theorem translation_three (t x : Fin 3) : iterate 1 t 3 x=x := by decide +revert
theorem translation_exact (t x : Fin 3) (h : t≠0) :
    iterate 1 t 1 x≠x ∧ iterate 1 t 2 x≠x := by revert t x; decide
theorem involution (t x : Fin 3) : iterate 2 t 2 x=x := by decide +revert
theorem involution_fixed (t x : Fin 3) : step 2 t x=x ↔ x=0-t := by decide +revert
theorem involution_exact (t x : Fin 3) (h : x≠0-t) : step 2 t x≠x :=
  fun e => h ((involution_fixed t x).1 e)
theorem displacement (m t a b : Fin 3) : step m t b-step m t a=m*(b-a) := by decide +revert
theorem evaluator_bridge (m t x : Fin 3) :
    SignalY.Audit.TernaryRule.eval (⟨fun _ _ => m,fun _ => t⟩ : SignalY.Audit.TernaryRule.Rule 1)
      (fun _ => x) 0 = step m t x := by revert m t x; decide
#print axioms evaluator_bridge
#print axioms translation_exact
#print axioms involution_fixed
#print axioms displacement
end SignalY.Audit.TernaryOrbit