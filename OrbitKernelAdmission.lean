import Lean
import SignalY.NiemeierPivotOrder
import SignalY.NiemeierGlue
import SignalY.NiemeierBinding
import SignalY.LeechParameterAudit
import SignalY.LeechGolayAdditionAudit
import AuditRepoSection886

open Lean Elab Command

/-- Admit only the named proof declarations whose transitive axioms are standard.
    This gates the proof dependencies, not whether a theorem models an orbit. -/
private def admitProof (decl : Name) : CommandElabM Unit := do
  let env ← getEnv
  match env.find? decl with
  | some (.thmInfo _) => pure ()
  | _ => throwError m!"{decl} is not a checked theorem"
  let axioms ← collectAxioms decl
  let unexpected := axioms.filter fun n =>
    n != ``propext && n != ``Classical.choice && n != ``Quot.sound
  if !unexpected.isEmpty then
    throwError m!"{decl} has unadmitted dependencies: {unexpected}"
  logInfo m!"{decl}: admitted; axioms {axioms}"

run_cmd
  for decl in [``SignalY.NiemeierGlue.gram24_elimination,
               ``SignalY.NiemeierGlue.pivotCheck_true,
               ``SignalY.NiemeierGlue.original_gram_binding,
               ``SignalY.NiemeierGlue.pivotOrder_complete,
               ``SignalY.NiemeierGlue.ordered_upper,
               ``SignalY.NiemeierGlue.ordered_diagonal,
               ``SignalY.NiemeierGlue.ordered_pivot_product,
               ``SignalY.NiemeierGlue.ordered_entry_below_zero,
               ``SignalY.NiemeierGlue.ordered_diag_entry,
               ``SignalY.NiemeierGlue.ordered_entry_reindex,
               ``SignalY.NiemeierGlue.pivotOrder_value_lt,
               ``SignalY.NiemeierGlue.KernelUnit.recovery_from_pivots,
               ``SignalY.NiemeierGlue.original_units_span,
               ``SignalY.Leech.golay_basis_closure,
               ``SignalY.Leech.golay_width_certificate,
               ``SignalY.Leech.golay_complement_check,
               ``SignalY.Leech.complement_arithmetic_check,
               ``SignalY.Leech.messagePath_check,
               ``SignalY.Leech.messagePath_encode,
               ``SignalY.Leech.golay_add_member,
               ``SignalY.Leech.KernelDecoder.reverse_prefix,
               ``SignalY.Leech.KernelDecoder.roundtrip,
               ``SignalY.Leech.golay_recovery,
               ``SignalY.Leech.message_roundtrip,
               ``SignalY.Leech.codeword_roundtrip,
               ``SignalY.Leech.encode24_eq_iff,
               ``SignalY.Leech.codewords_nodup,
               ``SignalY.Leech.golay_distinct,
               ``SignalY.Leech.KernelWeight.xor_weight_overlap,
               ``SignalY.Leech.KernelWeight.basis_even_overlap,
               ``SignalY.Leech.KernelWeight.codeword_even_basis_overlap,
               ``SignalY.Leech.KernelWeight.golay_weight_multiple_four,
               ``SignalY.Leech.KernelWeight.golay_weight_candidates,
               ``SignalY.Leech.KernelWeight.complement_weight_sum,
               ``SignalY.Leech.KernelSyndrome.column_bit,
               ``SignalY.Leech.KernelSyndrome.pair_signature_injective,
               ``SignalY.Leech.KernelSyndrome.no_weight_four,
               ``SignalY.Leech.KernelSyndrome.no_weight_twenty,
               ``SignalY.Leech.golay_weights,
               ``SignalY.ExtensionIntervalAudit.ReducedOrbit.rank_counts,
               ``SignalY.ExtensionIntervalAudit.ReducedOrbit.recover_reduced_basis,
               ``SignalY.ExtensionIntervalAudit.ReducedOrbit.catalogue_unique,
               ``SignalY.ExtensionIntervalAudit.ReducedOrbit.catalogue_sound,
               ``SignalY.ExtensionIntervalAudit.ReducedOrbit.catalogue_adjoin,
               ``SignalY.ExtensionIntervalAudit.ReducedOrbit.catalogue_covers,
               ``SignalY.ExtensionIntervalAudit.binary_subgroup_count,
               ``SignalY.ExtensionIntervalAudit.ReducedOrbit.span_nodup,
               ``SignalY.ExtensionIntervalAudit.ReducedOrbit.span_members_perm,
               ``SignalY.ExtensionIntervalAudit.ReducedOrbit.basis_rank,
               ``SignalY.ExtensionIntervalAudit.ReducedOrbit.subgroup_cardinality,
               ``SignalY.ExtensionIntervalAudit.binary_size_certificate,
               ``SignalY.ExtensionIntervalAudit.BinaryDimension.merge_member,
               ``SignalY.ExtensionIntervalAudit.BinaryDimension.meet_member,
               ``SignalY.ExtensionIntervalAudit.BinaryDimension.merge_subgroup,
               ``SignalY.ExtensionIntervalAudit.BinaryDimension.meet_subgroup,
               ``SignalY.ExtensionIntervalAudit.BinaryDimension.cardinal_balance,
               ``SignalY.ExtensionIntervalAudit.BinaryDimension.dimension_balance,
               ``SignalY.ExtensionIntervalAudit.binary_dimension_certificate,
               ``SignalY.ExtensionIntervalAudit.IntervalOrbit.adjoin_dimension,
               ``SignalY.ExtensionIntervalAudit.IntervalOrbit.recover_intermediate,
               ``SignalY.ExtensionIntervalAudit.IntervalOrbit.interval_fiber_count,
               ``SignalY.ExtensionIntervalAudit.IntervalOrbit.three_intermediate_bijection,
               ``SignalY.ExtensionIntervalAudit.three_intermediate_subgroups,
               ``SignalY.ExtensionIntervalAudit.IntervalOrbit.extension_count_top,
               ``SignalY.ExtensionIntervalAudit.IntervalOrbit.rank_one_count,
               ``SignalY.ExtensionIntervalAudit.IntervalOrbit.rank_one_extensions,
               ``SignalY.ExtensionIntervalAudit.IntervalOrbit.rank_two_extensions,
               ``SignalY.ExtensionIntervalAudit.IntervalOrbit.maximal_chain_product,
               ``SignalY.ExtensionIntervalAudit.maximal_chain_count,
               ``SignalY.ExtensionIntervalAudit.maximal_chain_mem_iff,
               ``SignalY.ExtensionIntervalAudit.root_valid,
               ``SignalY.ExtensionIntervalAudit.FlagReplay.maximalChains_nodup,
               ``SignalY.ExtensionIntervalAudit.FlagReplay.root_replay_complete,
               ``SignalY.ExtensionIntervalAudit.chain_connectivity_certificate,
               ``SignalY.ExtensionIntervalAudit.FlagNeighbors.adjacent_iff,
               ``SignalY.ExtensionIntervalAudit.FlagNeighbors.slots_exact,
               ``SignalY.ExtensionIntervalAudit.FlagNeighbors.slots_count,
               ``SignalY.ExtensionIntervalAudit.FlagNeighbors.exactly_six_neighbors,
               ``SignalY.ExtensionIntervalAudit.FlagReplay.rootShell_covers,
               ``SignalY.ExtensionIntervalAudit.FlagReplay.rootShell_sound,
               ``SignalY.ExtensionIntervalAudit.RootDistance.no_shell_skip,
               ``SignalY.ExtensionIntervalAudit.RootDistance.reach_bound,
               ``SignalY.ExtensionIntervalAudit.RootDistance.sixthWitness_exact,
               ``SignalY.ExtensionIntervalAudit.FlagMask.neighbor_bit,
               ``SignalY.ExtensionIntervalAudit.FlagMask.step_bit,
               ``SignalY.ExtensionIntervalAudit.FlagMask.step_represents,
               ``SignalY.ExtensionIntervalAudit.FlagMask.reach_represents,
               ``SignalY.ExtensionIntervalAudit.FlagMask.reach_from_index,
               ``SignalY.ExtensionIntervalAudit.distance_lower_six,
               ``SignalY.ExtensionIntervalAudit.FlagTransport.preimage,
               ``SignalY.ExtensionIntervalAudit.FlagTransport.reach_transport,
               ``SignalY.ExtensionIntervalAudit.FlagTransport.root_transport,
               ``SignalY.ExtensionIntervalAudit.FlagTransport.all_pairs_of_root_orbit,
               ``SignalY.ExtensionIntervalAudit.FlagMask.reach_outside,
               ``SignalY.ExtensionIntervalAudit.FlagMask.full_mask_of_carrier,
               ``SignalY.ExtensionIntervalAudit.FlagTransport.upper_mask_of_root_orbit,
               ``SignalY.ExtensionIntervalAudit.FlagTransport.image_subgroup,
               ``SignalY.ExtensionIntervalAudit.FlagTransport.image_rank,
               ``SignalY.ExtensionIntervalAudit.FlagTransport.root_neighbors_relabel,
               ``SignalY.ExtensionIntervalAudit.FlagTransport.root_orbit_covers,
               ``SignalY.ExtensionIntervalAudit.every_pair_reachable_six,
               ``SignalY.ExtensionIntervalAudit.distance_upper_six] do
    admitProof decl
