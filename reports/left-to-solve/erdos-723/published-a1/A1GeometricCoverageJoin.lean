import Std.Tactic.BVDecide.LRAT.Checker
import A1GeometricHandoff

namespace LeftToSolveOrder10.A1CoverageJoin

open Std.Sat Std.Tactic.BVDecide.LRAT Std.Tactic.BVDecide.LRAT.Internal
open A1ArchiveHandoff

abbrev A1Matrix := Fin 6 → Fin 19 → Bool

def CellID (i : Fin 6) (j : Fin 19) : PosFin 1573 :=
  ⟨100 * (i.val + 1) + (j.val + 1), by have hi := i.isLt; have hj := j.isLt; constructor <;> omega⟩

def HasFive (M : A1Matrix) : Prop :=
  ∀ i, (Finset.univ.filter fun j => M i j = true).card = 5

def VarsAgree (a : PosFin 1573 → Bool) (M : A1Matrix) : Prop :=
  ∀ i j, a (CellID i j) = M i j

private def allCells : List (Fin 6 × Fin 19) :=
  (List.finRange 6).flatMap fun i => (List.finRange 19).map fun j => (i,j)

def blockMatrix (M : A1Matrix) : CNF.Clause (PosFin 1573) :=
  (allCells.filter fun p => M p.1 p.2).map fun p => (CellID p.1 p.2,false)

def withBlockers (base : CNF (PosFin 1573)) (records : List A1Matrix) : CNF (PosFin 1573) :=
  ⟨base.clauses ++ (records.map blockMatrix).toArray⟩

private theorem blockade_false_iff_includes (a : PosFin 1573 → Bool) (M N : A1Matrix)
    (ha : VarsAgree a M) :
    (blockMatrix N).eval a = false ↔ ∀ i j, N i j = true → M i j = true := by
  constructor
  · intro h i j hn
    cases hm : M i j
    · have hm' : (CellID i j,false) ∈ blockMatrix N := by
        unfold blockMatrix
        apply List.mem_map.mpr
        refine ⟨(i,j), List.mem_filter.mpr ⟨?_, hn⟩, rfl⟩
        unfold allCells
        simp
      have hh : (blockMatrix N).eval a = true := by
        simp only [CNF.Clause.eval, List.any_eq_true]
        exact ⟨(CellID i j,false), hm', by simp [ha i j, hm]⟩
      rw [h] at hh
      contradiction
    · rfl
  · intro h
    apply eq_false_of_ne_true
    intro hc
    simp only [CNF.Clause.eval, List.any_eq_true] at hc
    obtain ⟨v, hv, hd⟩ := hc
    obtain ⟨⟨i,j⟩, hp, rfl⟩ := List.mem_map.mp hv
    have hs := h i j (List.mem_filter.mp hp).2
    simp [ha i j, hs] at hd

theorem blockerFalseExactly (a : PosFin 1573 → Bool) (M N : A1Matrix)
    (ha : VarsAgree a M) (hM : HasFive M) (hN : HasFive N) :
    (blockMatrix N).eval a = false ↔ M = N := by
  rw [blockade_false_iff_includes a M N ha]
  constructor
  · intro h
    funext i j
    have hs : (Finset.univ.filter fun x => N i x = true) =
        (Finset.univ.filter fun x => M i x = true) := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h i x (Finset.mem_filter.mp hx).2⟩
      · rw [hM, hN]
    have h' : j ∈ (Finset.univ.filter fun x => N i x = true) ↔
        j ∈ (Finset.univ.filter fun x => M i x = true) := by rw [hs]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h'
    cases hm : M i j <;> cases hn : N i j <;> simp_all
  · rintro rfl _ _ h
    exact h

private theorem archive_unsat_forces_record
    (base : CNF (PosFin 1573)) (records : List A1Matrix)
    (blocked : (withBlockers base records).Unsat)
    (recordsFive : ∀ N ∈ records, HasFive N)
    (M : A1Matrix) (hM : HasFive M) (a : PosFin 1573 → Bool) (ha : VarsAgree a M)
    (satBase : base.eval a = true) : ∃ N ∈ records, M = N := by
  classical
  by_contra h
  have hAll : ∀ c ∈ records.map blockMatrix, c.eval a = true := by
    intro c hc
    obtain ⟨N,hN,rfl⟩ := List.mem_map.mp hc
    by_cases hh : (blockMatrix N).eval a = true
    · exact hh
    · exact (h ⟨N,hN,(blockerFalseExactly a M N ha hM (recordsFive N hN)).mp
        (eq_false_of_ne_true hh)⟩).elim
  have hs : (withBlockers base records).eval a = true := by
    have hb := satBase
    simp only [CNF.eval, Array.all_eq_true] at hb
    have hm : ∀ x ∈ records, (blockMatrix x).eval a = true :=
      fun x hx => hAll _ (List.mem_map.mpr ⟨x,hx,rfl⟩)
    simpa [CNF.eval, withBlockers, Array.all_append] using And.intro hb hm
  have hz := blocked a
  rw [hs] at hz
  contradiction

private theorem relabelPreservesFive (M : A1Matrix) (hFive : HasFive M)
    (e : Equiv.Perm (Fin 6)) (f : Equiv.Perm (Fin 19)) :
    HasFive (fun i j => M (e i) (f j)) := by
  intro i
  have h : (Finset.univ.filter fun j => M (e i) (f j) = true).card =
      (Finset.univ.filter fun j => M (e i) j = true).card := by
    apply Finset.card_bij (fun j _ => f j)
    · intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
    · intro j _ k _ hj
      exact f.injective hj
    · intro j hj
      refine ⟨f.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, f.apply_symm_apply j⟩
      rw [Equiv.apply_symm_apply]
      exact (Finset.mem_filter.mp hj).2
  exact h.trans (hFive (e i))

/-- One coverage theorem with explicit premises for the checked archive inputs.
No order-10 or primitive-weight-19 exclusion is inferred from A1 coverage alone. -/
theorem geometricA1CoveredByArchive
    (base : CNF (PosFin 1573)) (records : List A1Matrix) (representatives : Fin 66 → A1Matrix)
    (realize : ∀ M : A1Matrix, ArchivedClauseWitness M →
      ∃ a : PosFin 1573 → Bool, VarsAgree a M ∧ base.eval a = true)
    (blocked : (withBlockers base records).Unsat)
    (recordsFive : ∀ N ∈ records, HasFive N)
    (recordClass : ∀ N ∈ records, ∃ k : Fin 66, ∃ e : Equiv.Perm (Fin 6),
      ∃ f : Equiv.Perm (Fin 19), ∀ i j, N i j = representatives k (e i) (f j))
    (A : A1Matrix) (hFive : HasFive A) (hRect : NoRectangle A) :
    ∃ k : Fin 66, ∃ e : Equiv.Perm (Fin 6), ∃ f : Equiv.Perm (Fin 19),
      ∀ i j, A i j = representatives k (e i) (f j) := by
  obtain ⟨e,f,⟨w⟩⟩ := geometricA1AdmitsArchiveSchema A hFive hRect
  let M : A1Matrix := fun i j => A (e i) (f j)
  obtain ⟨assign,hassign,hbase⟩ := realize M w
  have hM : HasFive M := relabelPreservesFive A hFive e f
  obtain ⟨N,hN,he⟩ := archive_unsat_forces_record base records blocked recordsFive M hM assign hassign hbase
  obtain ⟨k,r,c,hr⟩ := recordClass N hN
  refine ⟨k,e.symm.trans r,f.symm.trans c,fun i j => ?_⟩
  have h := hr (e.symm i) (f.symm j)
  rw [← he] at h
  simpa [M] using h

private theorem archiveCheckerSound (formula : CNF (PosFin 1573)) (trace : Array IntAction)
    (h : compactLratChecker (DefaultFormula.ofArray (#[none] ++ CNF.convertLRAT' formula))
      trace = .success) : formula.Unsat := by
  have hu := compactLratChecker_sound _ _
    (DefaultFormula.readyForRupAdd_ofArray _) (DefaultFormula.readyForRatAdd_ofArray _) h
  intro assign
  apply eq_false_of_ne_true
  intro hs
  apply hu assign
  simp only [Formula.formulaEntails_def, List.all_eq_true, decide_eq_true_eq]
  intro c hc
  simp only [Formula.toList, DefaultFormula.toList, DefaultFormula.ofArray, CNF.convertLRAT',
    Array.toList_append, Array.toList_map, List.cons_append, List.nil_append, id_eq,
    List.filterMap_cons_none, List.filterMap_map, List.map_nil, List.append_nil,
    List.mem_filterMap, Array.mem_toList_iff, Array.mem_iff_getElem] at hc
  obtain ⟨original, ⟨i, hi, rfl⟩, hconvert⟩ := hc
  rw [CNF.eval, Array.all_eq_true] at hs
  exact CNF.Clause.convertLRAT_sat_of_sat _ hconvert (hs i hi)

/-- The imported certificate must check against the same base and blocker order.
The base realization and archived label data are explicit, not trusted axioms. -/
theorem geometricA1CoveredAfterReplay
    (base : CNF (PosFin 1573)) (records : List A1Matrix) (representatives : Fin 66 → A1Matrix)
    (trace : Array IntAction)
    (checked : compactLratChecker
      (DefaultFormula.ofArray (#[none] ++ CNF.convertLRAT' (withBlockers base records)))
      trace = .success)
    (realize : ∀ M : A1Matrix, ArchivedClauseWitness M →
      ∃ a : PosFin 1573 → Bool, VarsAgree a M ∧ base.eval a = true)
    (recordsFive : ∀ N ∈ records, HasFive N)
    (recordClass : ∀ N ∈ records, ∃ k : Fin 66, ∃ e : Equiv.Perm (Fin 6),
      ∃ f : Equiv.Perm (Fin 19), ∀ i j, N i j = representatives k (e i) (f j))
    (A : A1Matrix) (hFive : HasFive A) (hRect : NoRectangle A) :
    ∃ k : Fin 66, ∃ e : Equiv.Perm (Fin 6), ∃ f : Equiv.Perm (Fin 19),
      ∀ i j, A i j = representatives k (e i) (f j) :=
  geometricA1CoveredByArchive base records representatives realize
    (archiveCheckerSound _ _ checked) recordsFive recordClass A hFive hRect

#print axioms geometricA1CoveredAfterReplay

#print axioms blockerFalseExactly
#print axioms geometricA1CoveredByArchive
end LeftToSolveOrder10.A1CoverageJoin
