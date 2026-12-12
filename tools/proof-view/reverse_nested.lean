import SignalY.ProofViewNestedGate

open SignalY.Recovery SignalY.ThreeLatticeSequence SignalY.ProofView.Eventuality
open SignalY.ProofView.NestedGate

namespace SignalY.ProofView.ReverseNested

open Lean Elab Command in
elab "#nested_recheck_artifacts" : command => do
  for name in [`SignalY.ProofViewEventuality, `SignalY.ProofViewNestedGate] do
    let path ← liftIO <| findOLean name
    logInfo m!"SYNEST|ARTIFACT|{path}"

#nested_recheck_artifacts

private def input (field : String) : IO Nat := do
  let some raw ← IO.getEnv ("SIGNAL_Y_NEST_" ++ field) | throw (IO.userError ("missing " ++ field))
  let some n := raw.toNat? | throw (IO.userError ("invalid " ++ field))
  pure n

def run : IO Unit := do
  let a ← input "A"
  let b ← input "B"
  let i ← input "INDEX"
  let w ← input "WIDTH"
  let m ← input "MID_WIDTH"
  let n ← input "END_WIDTH"
  let source ← input "SOURCE"
  let retained ← input "RETAINED"
  let goal ← input "TARGET"
  let missing := (← IO.getEnv "SIGNAL_Y_NEST_MISSING") == some "1"
  let candidate ← input "CANDIDATE"
  if n < 1 || m ≤ n || w ≤ m || w > 8 || i < 2 || i > 7 ||
      a ≥ 3^8 || source ≥ 3^w || retained ≥ 3^m || goal ≥ 3^n || candidate ≥ 3^m then
    throw (IO.userError "outside the held nested move bounds")
  if hb : b < 3 then
    let held : Fin 3 := ⟨b,hb⟩
    let k := w - m
    let j := m - n
    let s : LockedState Nat Nat (target a held) (k+(j+n)) :=
      ⟨target a held, rfl, fun word => word = decode (k+(j+n)) source⟩
    let original := decode (k+(j+n)) source
    let mid := decode (j+n) candidate
    let p := decode n goal
    let mem : Decidable (s.carrier original) := seedMembership (k+(j+n)) source held original
    IO.println s!"SYNEST|CASE|{a}|{b}|{i}|{w}|{m}|{n}|{source}|{retained}|{goal}|{candidate}|{if missing then 1 else 0}"
    let first := if missing then none else @recheckMove Nat Nat (target a held) (j+n) k s mid original mem
    match joinMoves (n:=n) (j:=j) (k:=k) s mid p first with
    | none => IO.println (if missing then "SYNEST|MISSING_INNER" else "SYNEST|GATED")
    | some chain =>
      IO.println s!"SYNEST|FORMED|{encode (k+(j+n)) chain.first.witness.val}|{encode (j+n) chain.second.witness.val}"
    IO.println "SYNEST|DONE"
  else throw (IO.userError "invalid held B")

/-- The gate does not require choosing a root when the first record is absent. -/
theorem no_inner_no_chain {A B : Type} {root : Tracework.Rel A B} {n j k : Nat}
    (s : LockedState A B root (k+(j+n))) (middle : Word (j+n)) (outer : Word n) :
    joinMoves (n:=n) (j:=j) (k:=k) s middle outer none = none := rfl

private def outerOnly : IO Unit := do
  let m ← input "MID_WIDTH"
  let n ← input "END_WIDTH"
  let mid ← input "RETAINED"
  let outer ← input "TARGET"
  if n < 1 || m <= n || m > 8 || mid >= 3^m || outer >= 3^n then
    throw (IO.userError "outside the outer pair bounds")
  let j := m - n
  if encode n (truncate n j (decode (j+n) mid)) != outer then
    throw (IO.userError "the outer observation does not match the projection")
  IO.println s!"SYNEST|OUTER_ONLY|{m}|{mid}|{n}|{outer}"
  IO.println "SYNEST|GATED|MISSING_INNER"
  IO.println "SYNEST|DONE"

#print axioms no_inner_no_chain

private def dispatch : IO Unit := do
  if (← IO.getEnv "SIGNAL_Y_NEST_MODE") == some "outer-only" then outerOnly
  else run

#eval dispatch
end SignalY.ProofView.ReverseNested
