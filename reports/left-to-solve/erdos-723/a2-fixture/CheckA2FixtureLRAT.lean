
import Std.Tactic.BVDecide.LRAT.Checker
import Std.Tactic.BVDecide.LRAT.Parser

open Std.Sat Std.Tactic.BVDecide.LRAT Std.Tactic.BVDecide.LRAT.Internal

private def parseClause (line : String) : IO (CNF.Clause (PosFin 12161)) := do
  let words := (line.trimAscii.toString.splitOn " ").filter (· != "")
  match words.reverse with
  | "0" :: revLits =>
    revLits.reverse.mapM fun s => do
      let some literal := s.toInt? | throw (IO.userError "bad DIMACS literal")
      if h : 0 < literal.natAbs ∧ literal.natAbs < 12161 then
        return (⟨literal.natAbs, h⟩, decide (0 < literal))
      else throw (IO.userError "literal outside reserved range")
  | _ => throw (IO.userError "missing DIMACS terminator")


/-- Preserve DIMACS variable numbers and original clause IDs in the checker,
while inheriting the standard compact LRAT checker's soundness. -/
theorem fixtureLRATSound (formula : CNF (PosFin 12161)) (trace : Array IntAction)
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

def main (args : List String) : IO UInt32 := do
  let [cnfPath, lratPath] := args
    | throw (IO.userError "usage: lean --run CheckA2FixtureLRAT.lean CNF LRAT")
  let contents ← IO.FS.readFile cnfPath
  let lines := (contents.splitOn "\n").filter fun line => !line.trimAscii.toString.isEmpty
  let header :: data := lines | throw (IO.userError "empty DIMACS file")
  unless header.trimAscii.toString == "p cnf 12160 91290" && data.length == 91290 do
    throw (IO.userError "unexpected fixture header or clause count")
  let clauses ← data.mapM parseClause
  let formula : CNF (PosFin 12161) := ⟨clauses.toArray⟩
  let trace ← loadLRATProof ⟨lratPath⟩
  let result := compactLratChecker (DefaultFormula.ofArray (#[none] ++ CNF.convertLRAT' formula)) trace
  match result with
  | .success =>
    IO.println s!"LRAT_OK clauses={formula.clauses.size} actions={trace.size}"
    return 0
  | _ =>
    IO.eprintln "LRAT rejected"
    return 1
