import AuditOccurrenceIdentity
namespace SignalY.OccurrenceIdentity

def uniqueIds (xs : List Event) : Prop := (xs.map Event.id).Nodup

def admitted (xs : List Event) (i : Nat) (ys : List Event) : Prop :=
  uniqueIds xs ∧ (∃ e ∈ xs, e.id = i) ∧ uniqueIds ys ∧
    (∀ e ∈ xs, ∀ f ∈ ys, e.id ≠ f.id)

theorem consume_unique (xs : List Event) (i : Nat) (h : uniqueIds xs) :
    uniqueIds (consume xs i) := by
  unfold uniqueIds at *
  unfold consume
  exact ((List.filter_sublist ..).map Event.id).nodup h

theorem replacement_unique (xs ys : List Event) (i : Nat)
    (h : admitted xs i ys) : uniqueIds (replace xs i ys) := by
  have hu := consume_unique xs i h.1
  unfold uniqueIds at *
  rw [replace, List.map_append, List.nodup_append]
  refine ⟨hu,h.2.2.1,?_⟩
  intro a ha b hb hab
  obtain ⟨e,he,heq⟩ := List.mem_map.mp ha
  obtain ⟨f,hf,hfq⟩ := List.mem_map.mp hb
  exact h.2.2.2 e ((consume_membership xs i e).1 he).1 f hf
    (heq.trans (hab.trans hfq.symm))

instance (xs : List Event) : Decidable (uniqueIds xs) := by
  unfold uniqueIds
  infer_instance

def admittedBool (xs : List Event) (i : Nat) (ys : List Event) : Bool :=
  decide (uniqueIds xs) && xs.any (fun e => e.id == i) &&
    decide (uniqueIds ys) &&
    xs.all (fun e => ys.all (fun f => e.id != f.id))

theorem admittedBool_spec (xs ys : List Event) (i : Nat) :
    admittedBool xs i ys = true ↔ admitted xs i ys := by
  simp [admittedBool,admitted,List.any_eq_true,List.all_eq_true,and_assoc]

def guardedReplace (xs : List Event) (i : Nat) (ys : List Event) :
    Option (List Event) :=
  if admittedBool xs i ys then some (replace xs i ys) else none

theorem guarded_replace_exact (xs ys : List Event) (i : Nat)
    (h : admitted xs i ys) : guardedReplace xs i ys = some (replace xs i ys) := by
  simp [guardedReplace,(admittedBool_spec xs ys i).2 h]

theorem guarded_replace_absent (xs ys : List Event) (i : Nat)
    (h : ¬ ∃ e ∈ xs, e.id = i) : guardedReplace xs i ys = none := by
  have hn : admittedBool xs i ys ≠ true := by
    intro he
    exact h ((admittedBool_spec xs ys i).1 he).2.1
  simp [guardedReplace,hn]

theorem surviving_order (xs : List Event) (i : Nat) :
    (consume xs i).Sublist xs := List.filter_sublist ..

#print axioms consume_unique
#print axioms replacement_unique
#print axioms admittedBool_spec
#print axioms guarded_replace_exact
#print axioms guarded_replace_absent
#print axioms surviving_order
end SignalY.OccurrenceIdentity