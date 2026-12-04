# Signal Y 406-R14: claim-to-theorem ledger

[R14 working draft, 383 physical pages](SignalY.pdf). This release integrates the center proofs into the main line; it does not change the scope of the R13 Setspace result. The tested integration commit is [e096ca6](https://github.com/signal-y-observatory/signal-y-observatory/commit/e096ca65c73b4651a6e958f9fca16cac2e9c16e7).

| PDF location | Evidence at the pinned source revision | Status and scope |
| --- | --- | --- |
| pp. 308–309: invisible coefficients and inverse | `invisible_coefficient_threshold`, `invisible_inverse_series` | Lean: signed coefficient representatives, exact divisibility, finite inverse modulo destination rows. |
| p. 311, §7.325.2: scalar plus annihilator | [`group_center_iff_locked_scalar`, `scalar_witness_unique_mod_terminal`](https://github.com/signal-y-observatory/signal-y-observatory/blob/e096ca65c73b4651a6e958f9fca16cac2e9c16e7/SignalY/SecondCenterDecomposition.lean) | Lean: scalar chosen at a maximal exponent; unique at the stated residue precision. |
| p. 322, equation (9) | [`central_discrepancy_equation_nine`](https://github.com/signal-y-observatory/signal-y-observatory/blob/e096ca65c73b4651a6e958f9fca16cac2e9c16e7/SignalY/SecondCenterDecomposition.lean) | Lean: scalar and annihilator witnesses recovered from centrality on the row-residue carrier. |
| pp. 322–324 and p. 381: second-center identity | [`group_second_iff_annihilator`, `lie_second_iff_annihilator`, `group_second_iff_lie_second`, `discrepancy_eq_commutator_of_annihilator`](https://github.com/signal-y-observatory/signal-y-observatory/blob/e096ca65c73b4651a6e958f9fca16cac2e9c16e7/SignalY/SecondCenterCorrespondence.lean) | Lean: both containments, all primes including 2; equality of ordered group and Lie returns under the two-sided annihilator hypothesis. This uses the concrete finite matrix laws modulo the row powers. |
| p. 378 §3402, corrected on p. 380 | `offdiag_exact_test_iff`; [`unrestricted_diagram_false`](tools/R12DiagramCounterexample.lean) | Lean: the positive gate is for elementary off-diagonal directions; the unrestricted diagram is false. The original six-page extract remains untouched. |
| p. 338 and pp. 382–383: Setspace | `master_identity`, `decoded_master_identity`, `dictionary_finite_master` in the separate [analytical lane](../verification/mathlib/) | Prior checked statements and receipts: infinite mathematical result in its convergence domain; finite dictionary result under exact-carrier and u64 hypotheses. The full 82-module optional lane was not rerun for R14. |
| pp. 326–327: general higher-stage scalar reconstruction | Diagonal congruence and connectivity conditions | Still open at general thresholds; no higher-center claim follows from the second-center proof. |

## Reproduction and boundary

At the integrated revision above:

- `lake build Verify StandaloneVerification` (Lean 4.36.0): **595 incremental jobs**, exit 0. New center declarations report only standard axioms, no `sorryAx` or native computation dependency; other historical declarations retain their own receipts.
- `cargo test --manifest-path rust/Cargo.toml --locked --release` (Rust 1.92.0): **164 passed, 0 failed, 1 ignored**. These tests do not prove Lean/Rust equivalence.
- [R14 builder](tools/build_r14.py) takes the exact [archived R13 PDF](https://github.com/signal-y-observatory/signal-y-observatory/blob/2eb5db0b1cb0265787d0e4d25a058d1d00aa6caf/publications/SignalY.pdf). It updates the cover, proof notices and p. 381, adds a note before the historical extract and a cross-reference to p. 383. The original extract and R13 dictionary page are retained.

The entire manuscript is not certified by this ledger. A separate identification with an abstract Lean endomorphism-group presentation, formal Rust refinement, and general higher-center results are not asserted.
