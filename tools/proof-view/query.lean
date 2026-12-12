import Lean
import SignalY.ThreeLatticeSequence
import SignalY.ProjectionBoundary
import SignalY.Tetracode

open Lean Elab Command

namespace SignalY.ProofView

-- The existing proof-container query also walks kernel expressions.
private partial def refs : Expr → List Name
  | .const n _ => [n]
  | .app f a => refs f ++ refs a
  | .lam _ t b _ | .forallE _ t b _ => refs t ++ refs b
  | .letE _ t v b _ => refs t ++ refs v ++ refs b
  | .mdata _ e => refs e
  | .proj n _ e => n :: refs e
  | _ => []

private def inScope (n : Name) : Bool :=
  ["SignalY.", "Tracework.", "EuclideanFamilies."].any fun p => n.toString.startsWith p

private def flat (s : String) : String :=
  ((s.replace "\n" " ").replace "\r" " ").replace "|" "¦"

set_option maxHeartbeats 1000000 in
elab "#signal_y_proof_view" : command => do
  if let some moduleName ← liftIO (IO.getEnv "SIGNAL_Y_PROOF_INDEX") then
    let env ← getEnv
    let some mid := env.getModuleIdx? moduleName.toName
      | throwError m!"module not imported: {moduleName}"
    for (n, ci) in env.constants.toList do
      if env.getModuleIdxFor? n == some mid && !n.isInternal then
        if let .thmInfo _ := ci then
          logInfo m!"SYV|THEOREM|{n}"
    logInfo m!"SYV|INDEXDONE|{moduleName}"
    return
  let raw ← liftIO <| IO.getEnv "SIGNAL_Y_PROOF_TARGET"
  let root := (raw.getD "SignalY.ThreeLatticeSequence.affine_locked_advance").toName
  let env ← getEnv
  match env.find? root with
  | some (.thmInfo _) => pure ()
  | _ => throwError m!"not an imported theorem: {root}"
  let axioms ← collectAxioms root
  logInfo m!"SYV|ROOT|{root}"
  for a in axioms do
    logInfo m!"SYV|AXIOM|{a}"
  let mut todo : List (Name × Nat) := [(root, 0)]
  let mut visited : List Name := []
  for _ in [:2000] do
    let (n, depth) :: rest := todo | break
    if visited.length >= 140 then break
    todo := rest
    if visited.contains n then continue
    visited := n :: visited
    let some ci := env.find? n | continue
    let ts := (refs ci.type).eraseDups
    let bs := (((ci.value? (allowOpaque := true)).map refs).getD []).eraseDups
    let all := (ts ++ bs).eraseDups
    let inside := all.filter inScope
    let kind := match ci with
      | .thmInfo _ => "theorem"
      | .axiomInfo _ => "axiom"
      | _ => "definition / other"
    let typ ← liftTermElabM <| Meta.ppExpr ci.type
    let body := if (ci.value? (allowOpaque := true)).isSome then "body available" else "body unavailable"
    logInfo m!"SYV|NODE|{n}|{kind}|{body}|{all.length - inside.length}|{flat (typ.pretty 150)}"
    if let some mid := env.getModuleIdxFor? n then
      if let some m := env.allImportedModuleNames[mid]? then
        logInfo m!"SYV|MODULE|{n}|{m}"
    for d in inside do
      let edge := if bs.contains d then
        if ts.contains d then "body + type" else "body"
        else "type only"
      logInfo m!"SYV|EDGE|{n}|{edge}|{d}"
    if depth < 4 then
      -- Queue proof references before type-only references at the same depth.
      for d in (inside.filter bs.contains ++ inside.filter (fun d => !bs.contains d)) do
        if !visited.contains d && !(todo.any fun q => q.1 == d) then
          todo := todo ++ [(d, depth + 1)]
  logInfo m!"SYV|DONE|{visited.length}"

end SignalY.ProofView

#signal_y_proof_view
