# R12 verification supplement (working draft)

This supplement follows Signal Y Cumulative Recovery 406-R11, kept intact as archival evidence. It supersedes only the proof-status statements and the unqualified §3402 diagram arrow identified below. Public source baseline: Observatory commit `0d67d80c5325efa32b52fb401a6797cd551f833b`; this candidate is not published upstream.

## Erratum: §3402, physical page 378

Retain the originating affine relation **B − A = r**. For an endomorphism X in the invisible ring N, retain the ordered products XY and YX before projecting to their difference. Define J₀ = 0 and Jₖ₊₁ = {X : XN ⊆ Jₖ and NX ⊆ Jₖ}.

The diagram's biconditional “[X,N] ⊆ Jₖ iff X ∈ Jₖ₊₁” is restricted to an elementary off-diagonal X = xEᵢⱼ with i ≠ j, as in §7.334.4, physical page 325. For elementary test Y, cases are zero, one surviving product, or paired reverse products in distinct diagonal coefficients. For a coefficientwise Jₖ, closure under sign and exact membership in the separated slots give the two ordered witnesses back. Do not apply the arrow to the diagonal carrier. With O = ℤ/8ℤ, X = 2I kills O[2] and commutes with all of N, yet X² = 4I ≠ 0; consequently X is not in J₁.

## New Lean coverage

`SignalY/AscendingAnnihilator.lean` proves two-sided ideal closure of the pre-annihilator, ideal closure and monotonicity of Jₖ, and Jₖ ⊆ Lₖ for the Lie upper center. The four printed axiom queries have no dependencies. The theorem uses explicit associative and distributive ring laws; it does not identify Lₖ with the ordinary coordinates of the multiplicative upper center.

`SignalY/AscendingAnnihilatorGate.lean` proves distinct return positions, the two-slot coefficient obligation, the one-sided/zero cases, and the family exact test. Axiom reports use only `propext` and `Quot.sound` where needed. The theorem is stated on the exact coefficient observations; the concrete arbitrary-carrier matrix/ideal binding remains separate.

## Rust evidence

`rust/tests/ascending_annihilator.rs` enumerates the 12 admitted finite carriers on R11 physical page 329. It checks the reported counts and compares complete membership sets for L₁ and Z₁(G), L₂ and Z₂(G), and L₂ and the preimage of the center modulo J₁. The bounded checker uses exact destination-row modulus, a verified inverse for each enumerated unit, and exhaustive group commutator comparisons for candidates not already in the previous center. It also checks the off-diagonal gate at depths 0–2, reproduces the diagonal counterexample and rejects out-of-scope inputs. All 12 cases additionally agreed for L₃ and Z₃(G), L₂ and S + J₂, and L₃ and S + J₃. These are finite observations, not universal theorems or a verified Rust refinement.

## Setspace update

Public commit `0d67d80` adds `SetspaceResidueBinding.lean` and `SetspaceResidueComplete.lean`. Under an adaptive schedule n < 3^k(n) at each positive index, `residue_term_exact` preserves the master term and `residue_master_identity` transfers the same ordered identity under −1 ≤ u ≤ 1 and Re(w) > 1 + |Re(z)|. This supersedes R11's open item for this particular adaptive-residue representation. It neither proves arbitrary coarse-residue recovery nor makes the representation necessary to derive the identity. The upstream receipt covers these modules with the master module; no fresh complete 72-module Mathlib run is claimed here.

## Three distinct structures and remaining obligations

Affine structure retains the original pair and signed commutator displacement. Exact membership retains matrix positions, both ordered products, and the full bounded carriers. Residues enforce each row modulus and preserve the diagonal congruence and adaptive Setspace observations only at admitted resolutions. No extra primitive lattice is introduced.

Still open in this bundle: a native Lean formalization of the full invisible-ring all-primes second-center theorem (§7.333), a general proof or counterexample for diagonal scalar reconstruction and third-center correspondence (§7.334), the full optional Mathlib rerun, and an implementation refinement theorem relating Lean and Rust. General Bareiss correctness and independently identified duplicate occurrences also remain separate. The separate Lean compiler receipts and Rust test evidence must not be confused with manuscript-wide verification.

## Local verification receipt

Lean 4.36.0: `lake build Verify StandaloneVerification`, 585 jobs, exit 0. The original targeted and aggregate builds populated some dependencies; this receipt is incremental. Rust 1.92.0: `cargo test --locked --release` from `rust/`, 155 passed, 0 failed, 1 ignored. This is core verification and executable test evidence, not a formal Lean-to-Rust implementation proof.
