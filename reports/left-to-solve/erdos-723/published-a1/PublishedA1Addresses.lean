
import Mathlib.Data.Fintype.Powerset

namespace LeftToSolveOrder10.PublishedA1

/-- The archive uses one-based coordinates in a decimal row/column address. -/
def archiveAddress (i : Fin 6) (j : Fin 19) : Nat := 100 * (i.val + 1) + (j.val + 1)

def decodeArchiveAddress (n : Nat) : Option (Fin 6 × Fin 19) :=
  if hr : 1 ≤ n / 100 ∧ n / 100 ≤ 6 then
    if hc : 1 ≤ n % 100 ∧ n % 100 ≤ 19 then
      some (⟨n / 100 - 1, by omega⟩, ⟨n % 100 - 1, by omega⟩)
    else none
  else none

theorem decodeArchiveAddress_roundtrip (i : Fin 6) (j : Fin 19) :
    decodeArchiveAddress (archiveAddress i j) = some (i,j) := by
  have hi := i.isLt
  have hj := j.isLt
  let n := 100 * (i.val + 1) + (j.val + 1)
  have hd : n / 100 = i.val + 1 := by dsimp [n]; omega
  have hm : n % 100 = j.val + 1 := by dsimp [n]; omega
  have hr : 1 ≤ n / 100 ∧ n / 100 ≤ 6 := by omega
  have hc : 1 ≤ n % 100 ∧ n % 100 ≤ 19 := by omega
  change decodeArchiveAddress n = some (i,j)
  rw [decodeArchiveAddress, dif_pos hr, dif_pos hc]
  apply congrArg some
  apply Prod.ext
  · apply Fin.ext
    change n / 100 - 1 = i.val
    omega
  · apply Fin.ext
    change n % 100 - 1 = j.val
    omega

/-- First entry in a1.recorded of Zenodo 4310317, w19-a1.7z. -/
def case1PositiveVariables : List Nat :=
  [101,102,103,104,105,201,206,207,208,209,
   301,310,311,312,313,402,414,415,416,417,
   503,506,510,514,518,604,607,615,618,619]

def case1 (i : Fin 6) (j : Fin 19) : Bool :=
  case1PositiveVariables.contains (archiveAddress i j)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem case1Shape :
    (∀ i : Fin 6, (Finset.univ.filter fun j => case1 i j = true).card = 5) ∧
    (∀ i m : Fin 6, i ≠ m →
      (Finset.univ.filter fun j => case1 i j = true ∧ case1 m j = true).card ≤ 1) ∧
    (∀ j : Fin 19, case1 0 j = true ↔ j.val < 5) := by
  decide

#print axioms decodeArchiveAddress_roundtrip
#print axioms case1Shape
end LeftToSolveOrder10.PublishedA1
