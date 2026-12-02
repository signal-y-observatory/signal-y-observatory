import SignalY.AffineEuclideanRecovery
import SignalY.GuardedHistory
import SignalY.Tetracode
import SignalY.ResidueCylinder
import SignalY.AffineLockedLattice
import SignalY.WolframComparison
import SignalY.AffineSignedResidue

/- Architecture contract: LockedState is the established AFFINE shape.
   Exact subset and residue cylinder are distinct movement stages.
   Do not redefine the affine lock as the whole Signal Y architecture.
   This bundle preserves existing theorems, not universal losslessness. -/
open SignalY.Recovery SignalY.RecursiveAffine SignalY.AffineProjection
open SignalY.ThreeLatticeSequence

namespace SignalY.AffineLockBundle

theorem affine_shape {A B : Type} {root : Tracework.Rel A B} {n : Nat}
    (s : LockedState A B root n) : s.relation = root := s.identity

theorem stage_contract {A B : Type} {root : Tracework.Rel A B} {n k : Nat}
    (s : LockedState A B root (k+n)) :
    (advance s).relation = root /\
    Closed (advance s).carrier /\
    (forall p, exactStage n k s.carrier p <-> residueStage n k s.carrier (encode n p)) /\
    (forall p, residueStage n k s.carrier (encode n p) <-> Hull (Image n k s.carrier) p) := by
  exact And.intro (advance_locked s) (And.intro (cycle_closed n k s.carrier)
    (And.intro (fun p => (cycle n k s.carrier p).1)
      (fun p => (cycle n k s.carrier p).2)))

theorem repeated_contract {A B : Type} {root : Tracework.Rel A B} {n k j : Nat}
    (s : LockedState A B root (j+(k+n))) :
    (advance (n:=n) (k:=k) (advance (n:=k+n) (k:=j) s)).relation = root /\
    (forall p, (advance (n:=n) (k:=k) (advance (n:=k+n) (k:=j) s)).carrier p <->
      Hull (Image n k (Image (k+n) j s.carrier)) p) := by
  exact And.intro (advance_locked _) (fun p => cycle_repeat n k j s.carrier p)

#print axioms affine_shape
#print axioms stage_contract
#print axioms repeated_contract
end SignalY.AffineLockBundle

#print axioms SignalY.AffineLattice.translated_characterization

#print axioms SignalY.AffineLattice.iterate_fixed_hull
#print axioms SignalY.AffineLattice.hull_fixed

#print axioms Growth.meet_distrib
#print axioms Growth.join_distrib
#print axioms Growth.meet_greatest
#print axioms Growth.join_least

#print axioms Tracework.ResidueGrowth.cylinder_meet
#print axioms Tracework.ResidueGrowth.cylinder_join
#print axioms Tracework.ResidueGrowth.cylinder_repeat
#print axioms Tracework.ResidueGrowth.cylinder_recover
#print axioms Tracework.ResidueGrowth.cylinder_order_reflect
#print axioms SignalY.CylinderConnection.hull_residue

#print axioms SignalY.Recovery.recover
#print axioms SignalY.Recovery.bounded
#print axioms SignalY.Recovery.reconstruct
#print axioms SignalY.AffineLattice.carrier_index_injective
#print axioms SignalY.AffineLattice.carrier_index_surjective
#print axioms SignalY.FastRecovery.exact_recovery
#print axioms SignalY.FastRecovery.expansion
#print axioms SignalY.FastRecovery.replay
#print axioms SignalY.AffineLockedLattice.signedCode_injective
#print axioms SignalY.AffineLockedLattice.signed_carrier_recovery
#print axioms SignalY.ThreeLatticeSequence.affine_locked_advance
#print axioms SignalY.ThreeLatticeSequence.affine_locked_repeat

#print axioms SignalY.Recovery.tetra_parent
#print axioms SignalY.Recovery.tetra_recover
#print axioms SignalY.Recovery.tetra_two_positions

#print axioms GuardedHistory.recover
#print axioms GuardedHistory.locked_history

#print axioms SignalY.AffineEuclideanRecovery.recovered_family_cycle

#print axioms SignalY.AffineSignedResidue.locked_bounded_unique
#print axioms SignalY.AffineSignedResidue.recover_roundtrip
#print axioms SignalY.AffineSignedResidue.locked_pair_roundtrip
#print axioms SignalY.AffineSignedResidue.affine_movement_recovery
#print axioms SignalY.AffineSignedResidue.ordered_affine_recovery
#print axioms SignalY.AffineSignedResidue.recovered_reverse

#print axioms SignalY.AffineSignedResidue.tree_roundtrip
#print axioms SignalY.AffineSignedResidue.tree_affine
#print axioms SignalY.AffineSignedResidue.record_endpoint

#print axioms SignalY.AffineSignedResidue.bounded_subset_recovery
#print axioms SignalY.AffineSignedResidue.saturation_adjunction
#print axioms SignalY.AffineSignedResidue.saturation_translation
#print axioms SignalY.AffineSignedResidue.tree_residue_commutes
#print axioms SignalY.AffineSignedResidue.saturation_idempotent
#print axioms SignalY.AffineSignedResidue.refinement_compose
#print axioms SignalY.AffineSignedResidue.refinement_compose_reverse
#print axioms SignalY.AffineSignedResidue.limiting_translation
#print axioms SignalY.AffineSignedResidue.limiting_idempotent
#print axioms SignalY.AffineSignedResidue.limiting_bounded_exact

#print axioms SignalY.AffineSignedResidue.limiting_closed
#print axioms SignalY.AffineSignedResidue.limiting_exact_iff_closed

#print axioms SignalY.AffineSignedResidue.crt_left
#print axioms SignalY.AffineSignedResidue.crt_right
#print axioms SignalY.AffineSignedResidue.crt_unique
#print axioms SignalY.AffineSignedResidue.crt_signed_roundtrip
#print axioms SignalY.AffineSignedResidue.crt_fold_roundtrip

#print axioms SignalY.AffineSignedResidue.locked_crt_pair

#print axioms SignalY.AffineSignedResidue.bezout_step
#print axioms SignalY.AffineSignedResidue.bezout_exit
#print axioms SignalY.AffineSignedResidue.bezout_certified_step

#print axioms SignalY.AffineSignedResidue.bezout_gcd_step
#print axioms SignalY.AffineSignedResidue.bezout_complete_exit
#print axioms SignalY.AffineSignedResidue.bezoutLoop_contract

#print axioms SignalY.AffineSignedResidue.automaticStage_valid
#print axioms SignalY.AffineSignedResidue.automaticStage_roundtrip
#print axioms SignalY.AffineSignedResidue.automaticStages_certified
#print axioms SignalY.AffineSignedResidue.locked_automatic_crt_pair
