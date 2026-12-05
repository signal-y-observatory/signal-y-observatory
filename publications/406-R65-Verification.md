# Cumulative Recovery 406-R65: proof-branch verification

[R65 review draft](SignalY-406-R65-Joint-Central-Lift-Fibers-Draft.pdf), 441 physical pages. This proof-branch checkpoint extends [R26](406-R26-Verification.md). The R15 archived manuscript remains available separately.

## Original proof-branch build receipts

- `lake build Verify StandaloneVerification`: **705 successful jobs**, exit 0.
- `cargo test --manifest-path rust/Cargo.toml --locked --release`: **236 passed, 0 failed, 0 ignored**.
- Manuscript SHA-256: `5cf0895aa373b01771ae30d99ad43d4d26b26b48f8d1aa60c2bbebf2c1c4b48e`.
- R65 checks §7.329.4 through `additive_fiber_translate`, `group_fiber_translate`, `equal_at_additive_witness`, and `difference_iff_image_gap`. The two codecs transport any finite enumeration of the shared kernel to a nonempty fiber. The equality of the fibers uses forward inclusion and an additive witness; it is not a general existence proof.
- The [targeted regression](../rust/tests/exact_terminal_reduction.rs) checks 44 reduced classes, 43 jointly liftable classes and 2,918 choices of solution origins. It independently exhausts all 16 lifts of one reduced class that is second-central in both senses and has neither lift. No one-sided case was seen.

## Integrated default-branch build

The R65 merge retains the R15 occurrence-identity modules and runs the combined sources.

- `lake build Verify StandaloneVerification`: **721 successful jobs**, exit 0.
- `cargo test --manifest-path rust/Cargo.toml --locked --release`: **239 passed, 0 failed, 0 ignored**.

## R27–R65 trace

| Revision | Physical page | Checked scope | Lean | Rust regression |
| --- | ---: | --- | --- | --- |
| R27 | 403 | exact nested affine fiber and path compatibility | [NestedAffineFibers](../SignalY/NestedAffineFibers.lean) | [nested_affine_fibers.rs](../rust/tests/nested_affine_fibers.rs) |
| R28 | 404 | minimum observation bundles and private removal witnesses | [MinimumObservationBundles](../SignalY/MinimumObservationBundles.lean) | [minimum_observation_bundles.rs](../rust/tests/minimum_observation_bundles.rs) |
| R29 | 405 | row-span equivalence and minimum scalar allocation | [LinearObservationAllocation](../SignalY/LinearObservationAllocation.lean) | [linear_observation_allocation.rs](../rust/tests/linear_observation_allocation.rs) |
| R30 | 406 | minimal incompatible supports and affine dimension bound | [MinimalIncompatibleSupport](../SignalY/MinimalIncompatibleSupport.lean) | [minimal_incompatible_support.rs](../rust/tests/minimal_incompatible_support.rs) |
| R31 | 407 | socle detection and mixed primary digit coordinates | [PrimarySocleObservation](../SignalY/PrimarySocleObservation.lean) | [primary_socle_observation.rs](../rust/tests/primary_socle_observation.rs) |
| R32 | 408 | Helly bound for finite primary affine cosets | [PrimaryCosetHelly](../SignalY/PrimaryCosetHelly.lean) | [primary_coset_helly.rs](../rust/tests/primary_coset_helly.rs) |
| R33 | 409 | private terminal directions and their direct sum | [PrivateTerminalDirections](../SignalY/PrivateTerminalDirections.lean) | [private_terminal_directions.rs](../rust/tests/private_terminal_directions.rs) |
| R34 | 410 | primary socle height and the automorphism obstruction | [PrimaryHeightFiltration](../SignalY/PrimaryHeightFiltration.lean) | [primary_height_filtration.rs](../rust/tests/primary_height_filtration.rs) |
| R35 | 411 | flag-compatible private alignment and discrepancy witnesses | [FlagCompatiblePrivateAlignment](../SignalY/FlagCompatiblePrivateAlignment.lean) | [flag_compatible_private_alignment.rs](../rust/tests/flag_compatible_private_alignment.rs) |
| R36 | 412 | the image and fibers of socle automorphism restriction | [SocleAutomorphismLift](../SignalY/SocleAutomorphismLift.lean) | [socle_automorphism_lift.rs](../rust/tests/socle_automorphism_lift.rs) |
| R37 | 413 | invisible endomorphism coefficients and additive lift fibers | [InvisibleEndomorphisms](../SignalY/InvisibleEndomorphisms.lean), [SocleAutomorphismLift](../SignalY/SocleAutomorphismLift.lean) | [invisible_endomorphisms.rs](../rust/tests/invisible_endomorphisms.rs) |
| R38 | 414 | the exact order-lowering filtration and nilpotence | [OrderLoweringFiltration](../SignalY/OrderLoweringFiltration.lean) | [order_lowering_filtration.rs](../rust/tests/order_lowering_filtration.rs) |
| R39 | 415 | geometric inverses and the invisible automorphism residue | [InvisibleAutomorphismFiltration](../SignalY/InvisibleAutomorphismFiltration.lean) | [invisible_automorphism_filtration.rs](../rust/tests/invisible_automorphism_filtration.rs) |
| R40 | 416 | exact socle lift defects and layerwise correction equations | [SplitSocleLifting](../SignalY/SplitSocleLifting.lean) | [split_socle_lifting.rs](../rust/tests/split_socle_lifting.rs) |
| R41 | 417 | the exact group commutator and right-ideal membership boundary | [ExactGroupCommutator](../SignalY/ExactGroupCommutator.lean) | [exact_group_commutator.rs](../rust/tests/exact_group_commutator.rs) |
| R42 | 418 | the sharp uniform maximal-exponent commutator length | [UniformMaximalExponent](../SignalY/UniformMaximalExponent.lean) | [uniform_maximal_exponent.rs](../rust/tests/uniform_maximal_exponent.rs) |
| R43 | 419 | the unique maximal exponent and combined nilpotence-class formula | [UniqueMaximalExponent](../SignalY/UniqueMaximalExponent.lean) | [unique_maximal_exponent.rs](../rust/tests/unique_maximal_exponent.rs) |
| R44 | 420 | the penultimate group–Lie center correspondence in ordinary coordinates | [PenultimateCorrespondence](../SignalY/PenultimateCorrespondence.lean) | [penultimate_correspondence.rs](../rust/tests/penultimate_correspondence.rs) |
| R45 | 421 | the exact two-sided invisible annihilator and its finite count | [ExactInvisibleAnnihilator](../SignalY/ExactInvisibleAnnihilator.lean) | [exact_invisible_annihilator.rs](../rust/tests/exact_invisible_annihilator.rs) |
| R46 | 422 | the scalar-plus-terminal group and ring centers and their exact counts | [ScalarTerminalCenter](../SignalY/ScalarTerminalCenter.lean) | [scalar_terminal_center.rs](../rust/tests/scalar_terminal_center.rs) |
| R47 | 423 | all uniform upper central stages and exact finite codes | [UniformCentralStages](../SignalY/UniformCentralStages.lean) | [uniform_central_stages.rs](../rust/tests/uniform_central_stages.rs) |
| R48 | 424 | disjoint affine fibers of ordered central discrepancy bundles | [OrderedCentralDiscrepancy](../SignalY/OrderedCentralDiscrepancy.lean) | [ordered_central_discrepancy.rs](../rust/tests/ordered_central_discrepancy.rs) |
| R49 | 425 | additive quotient kernels and private minimum-test witnesses | [AdditiveCentralTests](../SignalY/AdditiveCentralTests.lean) | [additive_central_tests.rs](../rust/tests/additive_central_tests.rs) |
| R50 | 426 | associative ideal gates and both exact quotient centers | [AssociativeIdealGate](../SignalY/AssociativeIdealGate.lean) | [associative_ideal_gate.rs](../rust/tests/associative_ideal_gate.rs) |
| R51 | 427 | coset coordinate stability and the conditional logarithm boundary | [CoordinateStability](../SignalY/CoordinateStability.lean) | [coordinate_stability.rs](../rust/tests/coordinate_stability.rs) |
| R52 | 428 | ordered replay and exact conjugation corrections | [ExactCorrectionCoordinates](../SignalY/ExactCorrectionCoordinates.lean) | [exact_correction_coordinates.rs](../rust/tests/exact_correction_coordinates.rs) |
| R53 | 429 | weighted leading residues of arbitrary left-nested commutators | [IteratedLeadingResidue](../SignalY/IteratedLeadingResidue.lean) | [iterated_leading_residue.rs](../rust/tests/iterated_leading_residue.rs) |
| R54 | 430 | terminal square-zero ideal and its nonzero right action | [TerminalRightAction](../SignalY/TerminalRightAction.lean) | [terminal_right_action.rs](../rust/tests/terminal_right_action.rs) |
| R55 | 431 | terminal upper center correspondence at every ordered depth | [TerminalUpperCenter](../SignalY/TerminalUpperCenter.lean) | [terminal_upper_center.rs](../rust/tests/terminal_upper_center.rs) |
| R56 | 432 | the exact order-p quotient lifting sequence | [OrderPLiftingObstruction](../SignalY/OrderPLiftingObstruction.lean) | [order_p_lifting_obstruction.rs](../rust/tests/order_p_lifting_obstruction.rs) |
| R57 | 433 | multiplicative representative transport without an ideal assumption | [MultiplicativeRepresentative](../SignalY/MultiplicativeRepresentative.lean) | [multiplicative_representative.rs](../rust/tests/multiplicative_representative.rs) |
| R58 | 434 | the stage-conditional central lifting criterion | [ConditionalCentralLifting](../SignalY/ConditionalCentralLifting.lean) | [conditional_central_lifting.rs](../rust/tests/conditional_central_lifting.rs) |
| R59 | 435 | the modulo-sixteen nonsaturation witness and both rejections | [NonsaturationRejection](../SignalY/NonsaturationRejection.lean) | [nonsaturation_rejection.rs](../rust/tests/nonsaturation_rejection.rs) |
| R60 | 436 | directional connecting cutoffs and exact diagonal unit transport | [DirectionalConnectingClasses](../SignalY/DirectionalConnectingClasses.lean) | [directional_connecting_classes.rs](../rust/tests/directional_connecting_classes.rs) |
| R61 | 437 | ambient central invariance and terminal ambient differences | [AmbientCentralInvariance](../SignalY/AmbientCentralInvariance.lean) | [ambient_central_invariance.rs](../rust/tests/ambient_central_invariance.rs) |
| R62 | 438 | exact terminal reduction and central image inclusions | [ExactTerminalReduction](../SignalY/ExactTerminalReduction.lean) | [exact_terminal_reduction.rs](../rust/tests/exact_terminal_reduction.rs) |
| R63 | 439 | exact terminal reduction digit loss and kernel count | [TerminalDigitLoss](../SignalY/TerminalDigitLoss.lean) | [exact_terminal_reduction.rs](../rust/tests/exact_terminal_reduction.rs) |
| R64 | 440 | complete terminal lift fibers and commutator variation | [CompleteTerminalLiftFiber](../SignalY/CompleteTerminalLiftFiber.lean) | [exact_terminal_reduction.rs](../rust/tests/exact_terminal_reduction.rs) |
| R65 | 441 | joint central lift fibers and the conditional image criterion | [JointCentralLiftFibers](../SignalY/JointCentralLiftFibers.lean) | [exact_terminal_reduction.rs](../rust/tests/exact_terminal_reduction.rs) |

These are Lean theorem checks and independent finite Rust regressions, not a formal Lean/Rust refinement result. Next: §7.330, the inhomogeneous terminal obstruction and exact consistency.
