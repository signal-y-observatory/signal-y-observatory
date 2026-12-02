import SignalY.NiemeierInverse
import SignalY.AffineLockBundle
import SignalY.GuardedHistory
open SignalY.Recovery SignalY.ThreeLatticeSequence
namespace SignalY.NiemeierGlue

-- Coefficient coordinates are scaled by 3.
-- The two replaced unit rows have pivots (1,0) and (0,1).
-- Therefore each scaled glue vector has unique pivot coefficients.
theorem pivot_recovery (a b : Int) :
    entry [glueRow a b] 0 0 = a /\ entry [glueRow a b] 0 6 = b := by
  simp [entry, glueRow, q]

-- Every remaining original coordinate is represented by a retained unit.
-- The missing two units are recovered by subtracting their glue tails.
def rowCombination (c : List Int) : List Int :=
  (List.range 24).map fun j =>
    (List.range 24).foldl (fun s i => s + (c[i]?.getD 0) * entry rows i j) 0

def unitRecovery (i : Nat) : List Int :=
  if i = 0 then (List.range 24).map fun j =>
    if j = 0 then 3 else if j = 6 then 0 else -(entry rows 0 j)
  else if i = 6 then (List.range 24).map fun j =>
    if j = 6 then 3 else if j = 0 then 0 else -(entry rows 6 j)
  else (List.range 24).map fun j => if i = j then 1 else 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem original_units_span : forall i : Fin 24,
    rowCombination (unitRecovery i.val) = unit i.val := by native_decide

theorem glue_affine_history {A B : Type} {root : Tracework.Rel A B} {m n : Nat}
    (path : GuardedHistory.Path m n) (s : LockedState A B root m) :
    (GuardedHistory.lockedMove path s).relation = root /\
    (forall x, GuardedHistory.exactMove path s.carrier x <->
      Exists (fun w => s.carrier w /\ GuardedHistory.move path w = x)) :=
  And.intro (GuardedHistory.locked_history path s) (GuardedHistory.recover path s.carrier)

#print axioms pivot_recovery
#print axioms original_units_span
#print axioms glue_affine_history
end SignalY.NiemeierGlue
