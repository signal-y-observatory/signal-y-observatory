# Signal Y §7.334: the next scalar reconstruction gate

On the concrete finite mixed-exponent row-residue carrier, the second Lie center is exactly **L₂ = S + J₂**, with S the invisible scalar carrier and J₂ the set of admitted matrices whose two ordered products with every admitted movement lie in the first two-sided annihilator K. This checks the structural gate named in §7.334.7 of the R14 manuscript; it does not assert that the third group and Lie centers agree.

## Recover the referent and retain the returns

- `first_annihilator_exact_support` checks the exact residue description of K. A nonmaximal source column must vanish; a maximal source column may retain a terminal coefficient modulo the original destination-row power.
- `locked_second_center_J2` recovers a scalar from any existing maximal-exponent diagonal slot. Relative to that slot, the remainder has zero right return in nonmaximal source columns and a terminal right return in maximal columns at the shared coordinate of an elementary test. Away from that coordinate only one return is present. Subtraction of the exact ordered returns then recovers the left return in K as well. Finite sums extend both tests to every admitted movement.
- `lie_second_iff_scalar_J2` packages both directions, including the empty carrier. Scalar commutation and the definition of J₂ prove the converse. The result works for every prime (including 2) and does not require dividing by 2.

The affine difference stays locked as B − A = r; the exact elementary directions retain source and destination; the residue-cylinder comparison uses the original row powers. No new lattice is assumed. The next obligation is to compare the third group and Lie central layers using the new gate; correspondence at arbitrary depth and formal Rust refinement remain open.

## Verification

Lean 4.36.0: `lake build Verify StandaloneVerification`, 597 incremental jobs, exit 0. The three new axiom receipts contain only standard Lean axioms, with no admitted proof or native computation dependency.

Rust 1.92.0: `cargo test --locked --release`, 165 passed, 0 failed, 1 previously ignored. The new bounded check covered 3,645 matrices on ten carriers, including 1,853 second-center members and 2,173 maximal-slot witnesses. It independently compares the K support test, the second Lie center, and S+J₂. These tests are not a formal refinement proof.
