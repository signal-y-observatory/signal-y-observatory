import LeanChecker

open Lean

namespace SignalY.ProofView

-- The standard checker CLI treats a normal target as a prefix. This entry
-- point calls the same replay routine for exactly one module.
unsafe def replayExact : IO Unit := do
  let some moduleName ← IO.getEnv "SIGNAL_Y_EXACT_REPLAY"
    | throw <| IO.userError "no exact replay module provided"
  initSearchPath (← findSysroot)
  let artifact ← findOLean moduleName.toName
  unless (← artifact.pathExists) do
    throw <| IO.userError s!"no compiled artifact for {moduleName}"
  IO.println s!"SYREPLAY|ARTIFACT|{artifact}"
  IO.println s!"SYREPLAY|READY|{moduleName}"
  replayFromImports moduleName.toName
  IO.println s!"SYREPLAY|PASSED|{moduleName}"

#eval replayExact

end SignalY.ProofView
