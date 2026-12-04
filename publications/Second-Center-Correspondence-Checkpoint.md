# Signal Y §7.333: second-center correspondence

The concrete Lean development now proves both containments of §7.333. On the finite mixed-exponent invisible coefficient carrier, the second center of the one-plus group and the second Lie center agree under the one-plus correspondence. Both are detected by the same exact criterion: for every admitted movement X, the Lie commutator belongs to the two-sided annihilator K. The proof works for every prime, including 2, and for every finite list of positive cyclic exponents, including the empty list.

Keep the ordered movements A = XN and B = NX, and compare r = B − A at the original destination-row powers. The exact elementary directions generate all admitted matrices in Lean. On a diagonal test the maximal-row return is zero. This forces the scalar part of the discrepancy to be terminal. The diagonal test then isolates the reverse coefficient for each off-diagonal test; keeping both ordered products gives the two terminal returns without trace cancellation or division by 2. The same argument works in the Lie lane with identity as the multiplier. For the group converse, cancel the ordered inverse of hg on the right. When the Lie commutator is in K, the actual group discrepancy is equal to it modulo the original rows.

## Checked declarations

- `annihilator_test_of_elementary`: lifts the exact elementary tests to arbitrary admitted inputs.
- `lie_second_iff_annihilator`: identifies the second Lie center with the K-test.
- `group_second_iff_annihilator`: identifies the concrete one-plus second center with the same K-test.
- `group_second_iff_lie_second`: states the concrete second-center correspondence directly.
- `discrepancy_eq_commutator_of_annihilator`: recovers the equality of group and Lie returns in every row residue whenever the K-test holds for that pair.

The group predicates here are defined by the finite row-residue matrix laws and the proved finite inverse. This is not a separate representation theorem for an abstract Lean endomorphism group, a higher-center theorem, or a refinement proof for Rust. The published R12 PDF predates this checkpoint.

## Verification

Lean 4.36.0: `lake build Verify StandaloneVerification` completed 595 incremental jobs. Axiom receipts for the new declarations contain standard axioms only, with no sorryAx or native computation dependency. Rust 1.92.0: `cargo test --locked --release`, 161 passed, zero failed, one previously ignored. The targeted finite check used actual ordered group commutators over 1,725,907 pairs on nine carriers, including 1,037,779 annihilating pairs with equal returns and 1,587 second-center members. This Rust result is bounded executable evidence, not the proof of the all-primes statement.
