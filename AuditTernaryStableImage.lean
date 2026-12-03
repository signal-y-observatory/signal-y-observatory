import AuditTernaryDimension
namespace SignalY.Audit.TernaryRule
open Tracework.RecursiveGrowth

def stableImage {n : Nat} (p : Rule n) (y : Space n) : Prop :=
  ∃ x : Space n, iterateEval p n x = y

theorem stable_forward {n : Nat} (p : Rule n) (y : Space n) (hy : stableImage p y) :
    stableImage p (eval p y) := by
  obtain ⟨x,hx⟩ := hy
  refine ⟨eval p x,?_⟩
  have e := iterate_add p 1 n x
  have e' := iterate_add p n 1 x
  rw [Nat.add_comm 1 n] at e
  rw [e'] at e
  change eval p (iterateEval p n x) = iterateEval p n (eval p x) at e
  rw [← e,hx]

theorem stable_injective {n : Nat} (p : Rule n) (a b : Space n)
    (ha : stableImage p a) (hb : stableImage p b) (e : eval p a = eval p b) : a=b := by
  obtain ⟨x,hx⟩ := ha
  obtain ⟨y,hy⟩ := hb
  rw [← hx,← hy] at e ⊢
  exact (collision_dimension_stable p 1 x y).2 e

noncomputable def stableList {n : Nat} (p : Rule n) : List (Space n) :=
  (ambientList n).filter (fun y => @decide (stableImage p y) (Classical.propDecidable _))

theorem stable_mem {n : Nat} (p : Rule n) (y : Space n) :
    y ∈ stableList p ↔ stableImage p y := by
  unfold stableList
  rw [List.mem_filter]
  constructor
  · intro h
    exact @of_decide_eq_true (stableImage p y) (Classical.propDecidable _) h.2
  · intro h
    exact ⟨ambient_exact n y,@decide_eq_true (stableImage p y) (Classical.propDecidable _) h⟩

theorem stable_distinct {n : Nat} (p : Rule n) : (stableList p).Nodup :=
  filter_distinct _ _ (ambient_distinct n)

theorem stable_surjective {n : Nat} (p : Rule n) (y : Space n) (hy : stableImage p y) :
    ∃ x : Space n, stableImage p x ∧ eval p x=y := by
  have hd : ((stableList p).map (eval p)).Nodup := by
    have hh (xs : List (Space n)) (hn : xs.Nodup) (hs : ∀ x ∈ xs, stableImage p x) :
        (xs.map (eval p)).Nodup := by
      induction xs with
      | nil => simp
      | cons x xs ih =>
        have h := List.nodup_cons.mp hn
        apply List.nodup_cons.mpr
        constructor
        · intro e
          obtain ⟨z,hz,he⟩ := List.mem_map.mp e
          have q := stable_injective p z x (hs z (by simp [hz])) (hs x (by simp)) he
          exact h.1 (q ▸ hz)
        · exact ih h.2 (fun z hz => hs z (by simp [hz]))
    exact hh _ (stable_distinct p) (fun x hx => (stable_mem p x).1 hx)
  apply Classical.byContradiction
  intro hn
  have hm : y ∉ (stableList p).map (eval p) := by
    intro h
    obtain ⟨x,hx,e⟩ := List.mem_map.mp h
    exact hn ⟨x,(stable_mem p x).1 hx,e⟩
  have hnd := List.nodup_cons.mpr ⟨hm,hd⟩
  have hs : (y :: (stableList p).map (eval p)) ⊆ stableList p := by
    intro z hz
    rcases List.mem_cons.mp hz with e|hz
    · subst z
      exact (stable_mem p y).2 hy
    · obtain ⟨x,hx,e⟩ := List.mem_map.mp hz
      rw [← e]
      exact (stable_mem p _).2 (stable_forward p x ((stable_mem p x).1 hx))
  have hlen := List.Nodup.length_le_of_subset hnd hs
  simp only [List.length_cons,List.length_map] at hlen
  omega

theorem stable_image_exact {n : Nat} (p : Rule n) (y : Space n) :
    (∃ x, stableImage p x ∧ eval p x=y) ↔ stableImage p y := by
  constructor
  · rintro ⟨x,hx,e⟩
    rw [← e]
    exact stable_forward p x hx
  · exact stable_surjective p y

#print axioms stable_injective
#print axioms stable_surjective
#print axioms stable_image_exact
end SignalY.Audit.TernaryRule