import Distinctions
import Lean

/-! Environment audit, separate from the textual declaration register.
Reports every theorem constant whose defining imported module is Distinctions.*,
including generated declarations present in this environment. -/
open Lean Elab Command
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let rows : Array (Name × Name) := env.constants.fold (fun acc n ci =>
    match ci with
    | .thmInfo _ =>
      match env.getModuleIdxFor? n with
      | some idx =>
        let mod := env.allImportedModuleNames[idx.toNat]!
        if mod.toString.startsWith "Distinctions." then acc.push (mod,n) else acc
      | none => acc
    | _ => acc) #[]
  let sorted := rows.qsort fun a b =>
    if a.1 == b.1 then Name.lt a.2 b.2 else Name.lt a.1 b.1
  let standard : List Name := [`propext,`Classical.choice,`Quot.sound]
  let mut nonstandard : Nat := 0
  let mut sorryCount : Nat := 0
  for (mod,n) in sorted do
    let axs ← collectAxioms n
    let extras := axs.filter fun ax => !standard.contains ax
    if !extras.isEmpty then
      nonstandard := nonstandard + 1
    if axs.contains `sorryAx then
      sorryCount := sorryCount + 1
    logInfo m!"AUDIT {mod} | {n} | axioms={axs.toList} | extra={extras.toList}"
  logInfo m!"AUDIT_TOTAL={sorted.size} NONSTANDARD={nonstandard} SORRY={sorryCount}"
