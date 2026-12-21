
import Mathlib.Data.Fintype.Powerset

namespace LeftToSolveOrder10.ArchivedA1Coverage

/-- Each row is fixed by inclusion once both rows have the same finite size.
Thus the all-negative blocker excludes exactly the marked matrix on this domain. -/
theorem blockerFailsExactly (M N : Fin 6 → Fin 19 → Bool)
    (hM : ∀ i, (Finset.univ.filter fun j => M i j = true).card = 5)
    (hN : ∀ i, (Finset.univ.filter fun j => N i j = true).card = 5) :
    (∀ i j, N i j = true → M i j = true) ↔ M = N := by
  constructor
  · intro h
    funext i j
    have hs : (Finset.univ.filter fun x => N i x = true) =
        (Finset.univ.filter fun x => M i x = true) := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h i x (Finset.mem_filter.mp hx).2⟩
      · rw [hM, hN]
    have hj : j ∈ (Finset.univ.filter fun x => N i x = true) ↔
        j ∈ (Finset.univ.filter fun x => M i x = true) := by rw [hs]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    cases hm : M i j <;> cases hn : N i j <;> simp_all
  · rintro rfl i j h
    exact h

/-- Matching relabeled matrices gives an explicit bijection of the original addresses. -/
theorem canonicalAgreementTransport (M N : Fin 6 → Fin 19 → Bool)
    (rM rN : Equiv.Perm (Fin 6)) (cM cN : Equiv.Perm (Fin 19))
    (h : ∀ i j, M (rM i) (cM j) = N (rN i) (cN j)) :
    ∃ r : Equiv.Perm (Fin 6), ∃ c : Equiv.Perm (Fin 19),
      ∀ i j, M i j = N (r i) (c j) := by
  refine ⟨rM.symm.trans rN, cM.symm.trans cN, fun i j => ?_⟩
  simpa using h (rM.symm i) (cM.symm j)

#print axioms blockerFailsExactly
#print axioms canonicalAgreementTransport

private def lines (s : String) : List String :=
  ((s.splitOn "\n").map fun x => x.trimAscii.toString).filter (· != "")

private def words (s : String) : List String :=
  (s.splitOn " ").filter (· != "")

private def readInt (s : String) : IO Int :=
  match s.toInt? with
  | some v => pure v
  | none => throw (IO.userError s!"bad integer: {s}")

private def readNat (s : String) : IO Nat :=
  match s.toNat? with
  | some v => pure v
  | none => throw (IO.userError s!"bad natural: {s}")

private def endZero (xs : List Int) : IO (List Int) :=
  match xs.reverse with
  | 0 :: tail => pure tail.reverse
  | _ => throw (IO.userError "missing zero terminator")

private def readMatrix (line : String) : IO (List Int × Array Bool) := do
  let "a" :: tokens := words line | throw (IO.userError "missing matrix marker")
  let lits ← endZero (← tokens.mapM readInt)
  unless lits.length == 30 && lits.eraseDups.length == 30 do
    throw (IO.userError "matrix does not have 30 distinct marks")
  let mut m := Array.replicate 114 false
  for v in lits do
    let n := v.toNat
    let r := n / 100
    let c := n % 100
    unless 0 < r && r ≤ 6 && 0 < c && c ≤ 19 do
      throw (IO.userError "matrix address out of range")
    m := m.set! ((r-1)*19 + (c-1)) true
  return (lits, m)

private def readLabel (line : String) : IO (Array Nat × Array Nat) := do
  let xs ← (words line).mapM readNat
  let r := xs.take 6
  let c := xs.drop 6
  unless r.mergeSort == List.range 6 && c.mergeSort == (List.range 19).map (· + 6) do
    throw (IO.userError "archived label is not a pair of permutations")
  return (r.toArray, (c.map (· - 6)).toArray)

private def carry (m : Array Bool) (p : Array Nat × Array Nat) : Array Bool :=
  ((List.range 6).flatMap fun i =>
    (List.range 19).map fun j => m[p.1[i]! * 19 + p.2[j]!]!).toArray

private def readFolder (p : System.FilePath) (file : String) : IO (List String) := do
  return lines (← IO.FS.readFile (p / file))

private def readCnf (p : System.FilePath) (file : String)
    (header : String) (count : Nat) : IO (List (List Int)) := do
  let h :: body ← readFolder p file | throw (IO.userError "missing DIMACS header")
  unless h == header && body.length == count do
    throw (IO.userError "wrong DIMACS header or count")
  body.mapM fun line => do endZero (← (words line).mapM readInt)

set_option maxRecDepth 10000 in
def audit (p : System.FilePath) : IO Unit := do
  let recorded ← (← readFolder p "a1.recorded").mapM readMatrix
  let rejected ← (← readFolder p "a1.rejected").mapM readMatrix
  let rLab ← (← readFolder p "a1.recorded.lab").mapM readLabel
  let xLab ← (← readFolder p "a1.rejected.lab").mapM readLabel
  unless recorded.length == 66 && rLab.length == 66 && rejected.length == 3300 && xLab.length == 3300 do
    throw (IO.userError "unexpected matrix or label count")
  let base ← readCnf p "a1.cnf" "p cnf 1572 5660" 5660
  let check ← readCnf p "a1.check.cnf" "p cnf 1572 9026" 9026
  unless check.take 5660 == base do
    throw (IO.userError "base CNF not preserved")
  let expected := (recorded ++ rejected).map fun m => (m.1.map Neg.neg).mergeSort
  unless (check.drop 5660).map (·.mergeSort) == expected && expected.eraseDups.length == 3366 do
    throw (IO.userError "blocker mismatch")
  let reps := (recorded.zip rLab).map fun (m,l) => carry m.2 l
  unless reps.eraseDups.length == 66 do
    throw (IO.userError "representative labels collapsed")
  for (m,l) in rejected.zip xLab do
    unless reps.contains (carry m.2 l) do
      throw (IO.userError "rejected record does not map to a representative")
  IO.println "A1_ARCHIVE_OK blockers=3366 rejected_maps=3300 representatives=66"

end LeftToSolveOrder10.ArchivedA1Coverage

def main (args : List String) : IO Unit := do
  let [p] := args | throw (IO.userError "usage: lean --run CheckA1ArchiveCoverage.lean EXTRACTED_ARCHIVE")
  LeftToSolveOrder10.ArchivedA1Coverage.audit ⟨p⟩
