# Signal Y §7.333: coefficient and scalar elimination checkpoint

Baseline: Observatory commit `0d67d80c5325efa32b52fb401a6797cd551f833b`, with the R12 working-draft changes. This cumulative patch includes R12. Apply it to the pinned baseline, not on top of a checkout where the R12 patch is already applied.

## Retain the concrete carrier

Keep B − A = r. An invisible endomorphism coefficient c maps a source cyclic summand of order p^aj to a destination of order p^ai. Killing the order-p source generator is the test p^ai ∣ c p^(aj−1). In `SignalY/SecondCenterCoefficients.lean`, `invisible_coefficient_threshold` proves this is equivalent to p^(ai+1−aj) ∣ c, with natural subtraction and aj > 0. `invisible_product_well_defined` proves that the product by a source representative descends to the destination residue, even when both representatives are changed by respective modulus multiples.

## Work backward from equation (9)

For the maximal diagonal row a=n+1, the manuscript writes d = s q + h, with q = 1+p t. `maximal_diagonal_scalar_zero` proves that if d and h vanish modulo p^n then s vanishes at that precision. `return_terminal` recovers p^n ∣ d from p^(n+1) ∣ p d. `paired_returns_terminal` retains this information at both destination precisions, and `return_test_scalar_zero` composes it with the scalar elimination gate. The proofs only require a nonzero integral base, so do not use odd-prime division or casework on individual primes.

Next connect these statements to the whole mixed-exponent coefficient matrix: prove that a maximal diagonal return from each elementary test is terminal, prove that the annihilator contribution h has the required row divisibility, and obtain the factor q from the multiplicative discrepancy identity. Then lift the elementary tests to the additive generating family and discharge both containments. No claim here closes the all-primes second-center theorem, the higher-center claims, or Rust implementation equivalence.

The new Rust tests are finite reference checks of the exact coefficient, lift, unit and return arithmetic over p = 2, 3, 5, 7, 11 and enumerated signed inputs. They do not certify arbitrary matrix or group behavior.

Verification: Lean 4.36.0, `lake build Verify StandaloneVerification`, 587 jobs, exit 0 (incremental); the new axiom receipts contain only standard axioms, no native computation axiom and no sorryAx. Rust 1.92.0, `cargo test --locked --release`, 157 passed, 0 failed, 1 ignored. The new targeted tests completed 584,150 comparisons (counts are checks, not independent inputs or theorem obligations).
