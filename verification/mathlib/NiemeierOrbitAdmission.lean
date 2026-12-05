import Lean
import NiemeierStructuralDet

open Lean Elab Command

run_cmd
  for decl in [``SignalY.NiemeierGlue.upperCheck_true,
               ``SignalY.NiemeierGlue.ordered_det,
               ``SignalY.NiemeierGlue.reindexCheck_true,
               ``SignalY.NiemeierGlue.original_det,
               ``SignalY.NiemeierGlue.e6_det,
               ``SignalY.NiemeierGlue.fourBlocks_det,
               ``SignalY.NiemeierGlue.baseCheck_true,
               ``SignalY.NiemeierGlue.base_binding,
               ``SignalY.NiemeierGlue.base_det_full,
               ``SignalY.NiemeierGlue.GramBridge.pair_sum,
               ``SignalY.NiemeierGlue.GramBridge.matrix_pairing,
               ``SignalY.NiemeierGlue.GramBridge.affine_entry,
               ``SignalY.NiemeierGlue.affineCheck_true,
               ``SignalY.NiemeierGlue.affine_binding,
               ``SignalY.NiemeierGlue.recovered_gram_det,
               ``SignalY.NiemeierGlue.original_gram_det] do
    let axioms ← collectAxioms decl
    let denied := axioms.filter fun a =>
      a != ``propext && a != ``Classical.choice && a != ``Quot.sound
    if !denied.isEmpty then
      throwError m!"{decl} depends on unadmitted axioms {denied}"
    logInfo m!"{decl}: admitted; axioms {axioms}"
