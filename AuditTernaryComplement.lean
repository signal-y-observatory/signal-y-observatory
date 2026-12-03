import AuditTernarySpanCount
namespace SignalY.Audit.TernaryRule
open SignalY.Recovery Tracework.RecursiveGrowth

def ambientList (n : Nat) : List (Space n) :=
  List.ofFn (indexedSpace n)

theorem ambient_exact (n : Nat) (w : Space n) : w ∈ ambientList n := by
  apply List.mem_ofFn.mpr
  exact ⟨spaceIndex n w,indexed_roundtrip n w⟩

theorem ambient_distinct (n : Nat) : (ambientList n).Nodup := by
  apply ofFn_distinct
  intro a b e
  exact (space_roundtrip n a).symm.trans
    ((congrArg (spaceIndex n) e).trans (space_roundtrip n b))

theorem filter_partition {α : Type} (p : α → Bool) (xs : List α) :
    (xs.filter p).length + (xs.filter (fun x => !p x)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : p x <;> simp [List.filter,h] <;> omega

theorem filter_distinct {α : Type} (p : α → Bool) (xs : List α)
    (h : xs.Nodup) : (xs.filter p).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hh := List.nodup_cons.mp h
    cases hp : p x
    · simpa [List.filter,hp] using ih hh.2
    · simp only [List.filter,hp,List.nodup_cons]
      exact ⟨fun e => hh.1 (List.mem_filter.mp e).1,ih hh.2⟩

noncomputable def spanTest {n k : Nat} (v : Fin n → Fin k → Fin 3) (w : Space n) : Bool :=
  @decide (w ∈ spanList v) (Classical.propDecidable _)

theorem spanTest_true {n k : Nat} (v : Fin n → Fin k → Fin 3) (w : Space n) :
    spanTest v w = true ↔ w ∈ spanList v := by
  unfold spanTest
  exact @decide_eq_true_iff (w ∈ spanList v) (Classical.propDecidable _)

noncomputable def extensionList {n k : Nat} (v : Fin n → Fin k → Fin 3) : List (Space n) :=
  (ambientList n).filter (fun w => !spanTest v w)

theorem extension_exact {n k : Nat} (v : Fin n → Fin k → Fin 3) (w : Space n) :
    w ∈ extensionList v ↔ ¬ ∃ x : Space k, spanMap v x = w := by
  unfold extensionList
  rw [List.mem_filter]
  constructor
  · intro h e
    have ht := (spanTest_true v w).2 ((span_list_exact v w).2 e)
    rw [ht] at h
    simp at h
  · intro h
    refine ⟨ambient_exact n w,?_⟩
    cases e : spanTest v w
    · rfl
    · exact False.elim (h ((span_list_exact v w).1 ((spanTest_true v w).1 e)))

theorem extension_count {n k : Nat} (v : Fin n → Fin k → Fin 3) (hv : independent v) :
    (extensionList v).Nodup ∧ (extensionList v).length = 3^n-3^k := by
  have hs := span_list_count v hv
  have ha := ambient_distinct n
  have hd := filter_distinct (spanTest v) (ambientList n) ha
  have hp : ((ambientList n).filter (spanTest v)).Perm (spanList v) := by
    apply (List.perm_ext_iff_of_nodup hd hs.1).2
    intro w
    rw [List.mem_filter,spanTest_true]
    exact ⟨And.right,fun h => ⟨ambient_exact n w,h⟩⟩
  have he := hp.length_eq
  rw [hs.2] at he
  have hpart := filter_partition (spanTest v) (ambientList n)
  rw [he] at hpart
  change 3^k + (extensionList v).length = (ambientList n).length at hpart
  have hn : (ambientList n).length = 3^n := List.length_ofFn
  rw [hn] at hpart
  exact ⟨filter_distinct _ _ ha,by omega⟩

theorem extension_admission {n k : Nat} (v : Fin n → Fin k → Fin 3) (hv : independent v) (w : Space n) :
    w ∈ extensionList v ↔ independent (extend v w) :=
  (extension_exact v w).trans (independent_extend v w hv).symm

#print axioms extension_exact
#print axioms extension_count
#print axioms extension_admission
end SignalY.Audit.TernaryRule