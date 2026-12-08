import AuditTernaryRule

/-! R130 §3.1.2, physical p. 28: exact one-dimensional orbit classes.
All finite checks below use the Lean kernel's ordinary decide. -/
namespace SignalY.Manuscript.R130.RuleOrbits
open SignalY.Audit.TernaryRule

def step (m t x : Fin 3) : Fin 3 := m*x+t

def lineRule (m t : Fin 3) : Rule 1 :=
  ⟨fun _ _ => m, fun _ => t⟩

theorem line_eval (m t x : Fin 3) :
    eval (lineRule m t) (fun _ => x) 0 = step m t x := by
  change (m*x+0)+t = m*x+t
  have hz : ∀ z : Fin 3, z+0=z := by decide
  rw [hz]

private theorem singleton_index (i : Fin 1) : i = 0 := by
  apply Fin.ext
  have h := i.isLt
  change i.val = 0
  omega

theorem line_all_rules (p : Rule 1) :
    p = lineRule (p.matrix 0 0) (p.translation 0) := by
  cases p with
  | mk m t =>
    have hm : m = fun _ _ => m 0 0 := by
      funext i j
      have hi : i = 0 := singleton_index i
      have hj : j = 0 := singleton_index j
      rw [hi,hj]
    have ht : t = fun _ => t 0 := by
      funext i
      rw [singleton_index i]
    unfold lineRule
    calc
      _ = Rule.mk (fun _ _ => m 0 0) t := congrArg (fun f => Rule.mk f t) hm
      _ = _ := congrArg (Rule.mk (fun _ _ => m 0 0)) ht

theorem parameters_detected :
    ∀ m t m' t' : Fin 3,
      step m t 0 = step m' t' 0 →
      step m t 1 = step m' t' 1 → m=m' ∧ t=t' := by decide

theorem constant_step :
    ∀ t x : Fin 3, step 0 t x = t ∧ step 0 t t = t := by decide

theorem identity_step :
    ∀ x : Fin 3, step 1 0 x = x := by decide

theorem nonzero_translation_least_three :
    ∀ t x : Fin 3, t ≠ 0 →
      step 1 t (step 1 t (step 1 t x)) = x ∧
      step 1 t x ≠ x ∧ step 1 t (step 1 t x) ≠ x := by decide

theorem reflection_unique_fixed :
    ∀ t x : Fin 3, step 2 t x = x ↔ x = 0-t := by decide

theorem reflection_remaining_pair :
    ∀ t x : Fin 3, x ≠ 0-t →
      step 2 t x ≠ x ∧ step 2 t (step 2 t x) = x := by decide

def parameterList : List (Fin 3 × Fin 3) :=
  (List.finRange 3).flatMap (fun m => (List.finRange 3).map (fun t => (m,t)))

theorem parameter_list_complete :
    ∀ m t : Fin 3, (m,t) ∈ parameterList := by decide

theorem parameter_list_nodup : parameterList.Nodup := by decide

theorem orbit_rule_counts :
    parameterList.length = 9 ∧
    (parameterList.filter (fun p => p.1 == 0)).length = 3 ∧
    (parameterList.filter (fun p => (p.1 == 1) && (p.2 == 0))).length = 1 ∧
    (parameterList.filter (fun p => (p.1 == 1) && (p.2 != 0))).length = 2 ∧
    (parameterList.filter (fun p => p.1 == 2)).length = 3 := by decide

#print axioms line_eval
#print axioms line_all_rules
#print axioms parameters_detected
#print axioms nonzero_translation_least_three
#print axioms reflection_unique_fixed
#print axioms reflection_remaining_pair
#print axioms orbit_rule_counts
end SignalY.Manuscript.R130.RuleOrbits
