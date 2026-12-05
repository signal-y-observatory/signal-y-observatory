# Cumulative Recovery 406-R17: proof-branch checkpoint

[R17 review draft](SignalY-406-R17-Exact-Fibers-Draft.pdf), physical p. 393, verifies the scalar results of §7.319.3 (p. 302). This draft is separate from the R14 PDF on the default branch.

| Claim | Lean declaration in [ExactMultiplicativeFibers.lean](../SignalY/ExactMultiplicativeFibers.lean) |
| --- | --- |
| Capped prime-power depth, including zero | `multiplier_depth` |
| Kernel period and equality of observations | `kernel_iff`, `same_observation_iff` |
| Each nonempty bounded fiber indexed by `Fin (p^v)` | `fiber_index` |
| Image membership and indexing by `Fin (p^(e-v))` | `image_iff`, `image_index` |
| Additive quotient-image correspondence on canonical representatives | `reduce_source`, `quotient_add`, `quotient_image_unique` |

The Lean proof uses signed integer representatives, a positive prime base for the prime-power specialization, and an explicitly bounded residue carrier for counting. The printed axiom receipts for the new main declarations contain only standard Lean axioms; no `sorryAx` or native computation dependency appears in them.

- `lake build Verify StandaloneVerification`: 609 jobs, exit 0.
- `cargo test --manifest-path rust/Cargo.toml --locked --release`: 172 passed, 0 failed, 0 ignored.
- The [independent bounded Rust oracle](../rust/tests/exact_multiplicative_fibers.rs) compared 64,112 targets across 1,362 multiplier cases, covering 47,490 nonempty fibers and 64,112 witnesses. It is not a Lean/Rust refinement proof.

General nested projection laws (§7.319.2), compatible limits (§7.319.5), and simultaneous Smith recovery (§7.320) remain separate. This does not certify the manuscript as a whole.
