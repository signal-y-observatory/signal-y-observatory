# Cumulative Recovery 406-R26: proof-branch verification

[R26 review draft](SignalY-406-R26-Inconsistency-Certificates-Draft.pdf), 402 physical pages. This is a proof-branch checkpoint extending [R17](406-R17-Verification.md); the counts below are not the default-branch counts.

| Checkpoint | Physical page | Lean source | Checked scope |
| --- | ---: | --- | --- |
| R18 | 394 | [NestedResidueProjection](../SignalY/NestedResidueProjection.lean) | Nested arithmetic projection laws and compatible convolution prefixes |
| R19 | 395 | [CompatibleSignedResidues](../SignalY/CompatibleSignedResidues.lean) | Bounded signed recovery and coherent digit families |
| R20 | 396 | [SimultaneousSmithRecovery](../SignalY/SimultaneousSmithRecovery.lean) | Simultaneous admission and exact witness counts, conditional on a supplied diagonalization |
| R21 | 397 | [SmithPrecisionLoss](../SignalY/SmithPrecisionLoss.lean) | Sharp uniform precision bound and invisible free directions |
| R22 | 398 | [AffineSections](../SignalY/AffineSections.lean) | Affine sections, kernel defect, and nonsplitting of the reduction from mod p² to mod p |
| R23 | 399 | [CompatibleNestedSections](../SignalY/CompatibleNestedSections.lean) | Kernel correction equations and coherent choices from finite branching and feasible prefixes |
| R24 | 400 | [FixedWidthReconstruction](../SignalY/FixedWidthReconstruction.lean) | Signed arithmetic budgets and uniqueness of bounded rational values |
| R25 | 401 | [GlobalAffineFiber](../SignalY/GlobalAffineFiber.lean) | Common-kernel fiber and image-quotient obstruction |
| R26 | 402 | [LinearInconsistency](../SignalY/LinearInconsistency.lean) | Pairwise counterexample, exact field-linear separating rows, and failed rows under a supplied Smith reduction |

R26 theorem receipts: `binary_every_pair_feasible`, `binary_no_common_witness`, `matrix_inconsistent_iff_row`, and `smith_inconsistent_iff_failed_row`.

- `lake build Verify StandaloneVerification`: **627 jobs**, exit 0.
- `cargo test --manifest-path rust/Cargo.toml --locked --release`: **185 passed, 0 failed, 0 ignored**.
- [Targeted Rust regression](../rust/tests/linear_inconsistency.rs): 23,779 field-linear systems, 15,231 checked separating rows, and 317 prime-power diagonal targets.

The field proof applies in arbitrary finite dimensions over a field. The prime-power proof assumes verified Smith action and divisor data; it does not compute a Smith normal form. The Rust regression is finite evidence, not a formal Lean/Rust refinement proof. The next manuscript obligation is §7.321.3, nested affine fibers and path compatibility.
