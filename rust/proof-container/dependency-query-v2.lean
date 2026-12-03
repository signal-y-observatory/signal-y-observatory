import SignalY
import SignalYExternal
open Lean Elab Command
partial def syRefs : Expr → List Name
 | .const n _ => [n]
 | .app f a => syRefs f ++ syRefs a
 | .lam _ t b _ => syRefs t ++ syRefs b
 | .forallE _ t b _ => syRefs t ++ syRefs b
 | .letE _ t v b _ => syRefs t ++ syRefs v ++ syRefs b
 | .mdata _ e => syRefs e
 | .proj n _ e => n :: syRefs e
 | _ => []
elab "#sydeps " n:ident : command => do
 let env ← getEnv
 let mut pending : List Name := [n.getId]
 let mut seen : List Name := []
 while !pending.isEmpty do
  match pending with
  | [] => break
  | a :: rest =>
   pending := rest
   if seen.contains a then continue
   seen := a :: seen
   if let some ci := env.find? a then
    let refs := (syRefs ci.type ++ (ci.value?.map syRefs).getD []).eraseDups
    for r in refs do
     logInfo m!"SYEDGE|{a}|{r}"
     if (r.toString.startsWith "SignalY." || r.toString.startsWith "External" || r.toString.startsWith "Tracework." || r.toString.startsWith "EuclideanFamilies.") then
      pending := r :: pending
#sydeps ExternalAudit006.bitFaithful
#sydeps ExternalAudit006.contextBridge
#sydeps ExternalAudit007.pentagram_min
#sydeps ExternalAudit007.pentagram_recover
#sydeps ExternalAudit007.pentagram_witness
#sydeps ExternalAudit007.square_min
#sydeps ExternalAudit007.square_recover
#sydeps ExternalAudit007.square_witness
#sydeps ExternalAudit008.pentagram
#sydeps ExternalAudit008.square
#sydeps ExternalAudit009.balance_comp
#sydeps ExternalAudit009.pentagram_balance
#sydeps ExternalAudit009.square_balance
#sydeps ExternalAudit009.total_comp
#sydeps ExternalAudit010.bound
#sydeps ExternalAudit011.invariants
#sydeps ExternalAudit011.lower
#sydeps ExternalAudit013.bridge
#sydeps ExternalAudit014.exclusion
#sydeps ExternalAudit015.multiplicity
#sydeps ExternalAudit016.faithful
#sydeps ExternalAudit016.recover
#sydeps ExternalAudit016.transport
#sydeps ExternalAudit017.actualBinding
#sydeps ExternalAudit017.attaining
#sydeps ExternalAudit017.autoFaithful
#sydeps ExternalAudit017.balanceExact
#sydeps ExternalAudit017.capacity
#sydeps ExternalAudit017.complete
#sydeps ExternalAudit017.countStep
#sydeps ExternalAudit017.emptyPositive
#sydeps ExternalAudit017.entryCorrect
#sydeps ExternalAudit017.exclusionCount
#sydeps ExternalAudit017.globalLower
#sydeps ExternalAudit017.pentagramAttains
#sydeps ExternalAudit017.pentagramIdentity
#sydeps ExternalAudit017.pentagramMinimum
#sydeps ExternalAudit017.signCorrespondence
#sydeps ExternalAudit017.squareAttains
#sydeps ExternalAudit017.squareIdentity
#sydeps ExternalAudit017.squareMinimum
#sydeps ExternalAudit017.totalLength
#sydeps ExternalAudit017.unique
#sydeps ExternalAudit021.response_projection
#sydeps ExternalAudit033.recoverTuple
#sydeps ExternalAudit033.recoverTupleIndex
#sydeps ExternalAudit033.tupleFaithful
#sydeps ExternalAudit033.tupleLength
#sydeps ExternalAudit033.unifiedCarrier
#sydeps ExternalAudit037.multiplicativeDelta
#sydeps ExternalAudit037.packedProduct
#sydeps ExternalAudit038.residueTransport
#sydeps ExternalRelativity.interval_identity
#sydeps ExternalRelativityRational.preserve
#sydeps ExternalRelativityRational.recoverT
#sydeps ExternalRelativityRational.recoverX
#sydeps ExternalSubset.join_dist
#sydeps ExternalSubset.meet_dist
#sydeps ExternalTetra.distance
#sydeps ExternalTetra.nonzero_weight
#sydeps SignalY.ThreeLatticeSequence.advance_alignment
#sydeps SignalY.ThreeLatticeSequence.advance_locked
#sydeps SignalY.ThreeLatticeSequence.affine_locked_advance
#sydeps SignalY.ThreeLatticeSequence.affine_locked_repeat
#sydeps SignalY.ThreeLatticeSequence.anchored_projection
#sydeps SignalY.ThreeLatticeSequence.locked_cycle
#sydeps SignalY.ThreeLatticeSequence.locked_history
#sydeps SignalY.AffineLockBundle.repeated_contract
#sydeps SignalY.AffineEuclideanRecovery.coefficient_cycle
#sydeps SignalY.GlueAB.endpoint_valid_image
#sydeps EuclideanFamilies.spanE8
#sydeps SignalY.AffineEuclideanRecovery.spanE7
#sydeps SignalY.AffineEuclideanRecovery.spanE6
