# Signal Y §7.333: group discrepancy checkpoint

Pinned public Observatory baseline: `0d67d80c5325efa32b52fb401a6797cd551f833b`. This patch includes R12 and both earlier §7.333 checkpoints. Apply to the pinned baseline, not on top of a preceding draft patch.

## The actual discrepancy

Retain B − A = r and the ordered products. For g = I+N and h = I+X, retain [g,h] in the order g h g⁻¹ h⁻¹. Set C = [g,h]−I. The matrix proof establishes C(hg) ≡ NX−XN at the destination-row moduli p^a(i). In multiplying out C(hg), first cancel h⁻¹h, then g⁻¹g. The verifier does not replace [g,h] with a Lie commutator or commute the inverse factors.

## Why it is well defined

`SecondCenterGroupDiscrepancy.lean` proves associativity of the actual finite-sum product and that product respects row congruence for maps compatible with the source and destination moduli. Multiplication of one-plus matrices adds the corrections and their ordered product; these corrections stay in the invisible coefficient carrier. The commutator defect is also invisible.

Depth d is the exact coefficient condition p^(a(i)+d−a(j)) | X(i,j) with natural subtraction. Depths add under composition; once the depth reaches a bound on the source exponents, the resulting matrix is row-zero. The alternating finite geometric series therefore gives both inverse identities modulo the original rows. This constructs the inverse certificates used in the discrepancy theorem rather than merely assuming them.

## Equation (9) and the remaining center gate

`discrepancy_equation_nine` takes the explicit premise C ≡ sI+H with H in the full two-sided annihilator. Since hg has the form I plus an invisible correction, multiplying H by hg retains H modulo rows. Thus NX−XN ≡ s(hg)+H, exactly the row equation needed by the prior maximal-diagonal and off-diagonal elimination proofs.

The prerequisite remains: prove that centrality gives the required scalar-plus-annihilator decomposition on the concrete carrier, then assemble both containments for the all-primes second-center theorem. No unbounded third-center result or formal implementation refinement is claimed.

**Verification receipt.** Lean 4.36.0, `lake build Verify StandaloneVerification`: 591 jobs, exit 0 (incremental). The new printed axiom receipts list only propext and Quot.sound, with no sorryAx or native computation axiom. Rust 1.92.0, `cargo test --locked --release`: 159 passed, 0 failed, 1 ignored. The targeted finite check validated 6,169 inverses and 397,003 ordered discrepancy pairs, 326,906 of them noncommuting. These are bounded executable checks, not a Lean-to-Rust implementation proof.
