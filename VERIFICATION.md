# Signal Y verification checkpoint

## Evidence navigation

- [Three-pane viewer](tools/proof-view/DISCRETE-REFERENT-BALLS.md): live Lean checks of a submitted integer displacement before and after a common shift.
- [Witnessed finite flat replay](tools/proof-view/LAYER-EVIDENCE.md): a separate Windows replay for the exact witness and projection boundary in the ternary model.
- [Discrete-ball proofs](BALL-GRAPH.md#replay-the-proofs) and [Buckyball proofs](BUCKYBALL.md#replay-and-scope): standalone Lean checks for the specified additive graph and ideal cage models. These are not checks of every Rust or manuscript claim.

- [R65 integrated checkpoint](publications/406-R65-Verification.md): 721 Lean build jobs and 239 Rust tests passed (0 failed, 0 ignored), at the recorded integrated source state.
- [Current manuscript evidence index](publications/READING-EDITION-EVIDENCE.md): later standalone and bounded verification receipts, with their scope.

The historical checkpoints below remain revision-specific. Neither publication updates nor these receipts establish a fresh HEAD build or formal Lean/Rust refinement.

## Historical baseline

Lean 4.36.0; combined candidate build: 392 jobs, exit 0.
Rust library regression: 126 passed, 0 failed, 1 ignored; exit 0.
Active core imports: 169; external proof modules: 22.
The standalone legacy Connected.lean bundle was excluded from the aggregate and publication; its original source is preserved locally and in the original repository.
Reconciliation: canonical signed carrier declarations, public matrix adjoint proofs, removed missing witness bundle import.
These results certify compilation and the stated tests, not all manuscript claims or Lean/Rust equivalence.
Original public baseline: birdiewildesings-web/1 commit 32f0471.

## Migration integration - 2026-12-02

- Commit: eaea41c5d5574cf89483765f9c757d830c23bb36.
- Module: [SignalY/MigrationEquivalence.lean](SignalY/MigrationEquivalence.lean).
- Command: `lake build +SignalY.MigrationEquivalence Verify`.
- Result: 394 jobs, exit 0; existing dependencies reused.
- Axioms: exactStage_preserved (propext); carrier_transport_preserved (none); compressed_transport_preserved (propext, Quot.sound).
- Independent clean baseline and Lean/Rust equivalence remain separate obligations.

## Independent baseline and expanded coverage

- Independent baseline 7df415dd7be1b5cb6af549711d9e2c809cb23ecb: clean checkout, 395 jobs, exit 0, 831.72 seconds.
- Eleven standalone Lean files individually compiled, all exit 0.
- Default lake build now includes StandaloneVerification alongside Verify.
- Expanded incremental build: 417 jobs, exit 0; all tracked Lean files have compiled artifacts.
- This does not establish every manuscript claim or Rust equivalence.

## Retained witness migration

- Ten local Lean audit modules recovered from the Observatory candidate workspace and included in StandaloneVerification.
- Incremental default build: 437 jobs, exit 0; no flagged error or sorryAx lines in build log.
- 36 theorem/lemma declarations by source inventory; Rust correspondence remains a separate obligation.

## Ternary rule recovery

- Three local ternary audit modules migrated; legacy Connected imports replaced with canonical Coordinates imports.
- Default incremental build: 443 jobs, exit 0; no flagged error or sorryAx lines.
- 17 theorem/lemma declarations, including both finite rule index roundtrips and exact meet preservation.

## Aggregate and extension interval recovery

- Five local modules individually compiled and integrated into default verification: 453 jobs, exit 0.
- 20 theorem/lemma declarations. No flagged error or sorryAx lines in build log.
- Five finite enumeration certificates use native_decide and depend on generated native computation axioms; they are not kernel-only certificates.
- The predecessor and extension theorems are axiom-independent. Separate roots preserve overlapping historical definitions.

## Section 882-915 recovery checkpoints

- Six historical section modules individually compiled and integrated as separate roots: 465 jobs, exit 0, 91.88 seconds incremental.
- 129 theorem/lemma occurrences, including repeated historical declarations. Name coverage comparison reported no missing names; statement equivalence is not yet established.
- Finite enumeration, distance and carrier recovery certificates may depend on native_decide generated axioms. No kernel-only claim is made for these certificates.

## Niemeier aggregate identity recovery

- Recovered SignalY/NiemeierIdentity.lean and imported it into SignalY.lean. Both original statements retained; inverse proof closed by reflexivity and Gram equality proved by decide.
- Individual compilation exit 0 (30.52 seconds); integrated build 467 jobs, exit 0 (129.31 seconds).
- all_inverse_rows uses propext, Classical.choice, Quot.sound; all_gram_rows uses propext. Neither reports native_decide axioms or sorryAx.
- Existing gram24_elimination uses native_decide; formal Bareiss-to-determinant correspondence remains open in this audit.


### Niemeier pivot and original Gram recovery

`SignalY/NiemeierPivotRecovery.lean` certifies the two unit pivots, 22 scaled pivots, required zero entries, and equality of the explicit Gram matrix with the original gram24 construction. Both certificates use native_decide. Integrated default build: 469 jobs, exit 0. These certificates do not establish general determinant or Bareiss correctness.


### Niemeier ordered pivot recovery

SignalY/NiemeierPivotOrder.lean verifies coordinate completeness, upper triangular zero entries, exact diagonal and pivot product 3^22 using native_decide. Default build: 471 jobs, exit 0. Determinant invariance and the determinant binding remain separate obligations.

### Optional structural determinant verification

The optional verification/mathlib lane proves determinant one for the original gram24 over rationals via coordinate permutation, triangular pivots, four E6 blocks and affine Gram reconstruction. Canonical cached build exit 0 (27.14 seconds); seven native computation certificates, no sorryAx. General Bareiss correctness and full three-lattice dependency remain open. See [verification instructions](verification/mathlib/README.md).

### Niemeier glue carrier binding (CP-R07)

`SignalY/NiemeierGlueBinding.lean` binds the original coefficient rows to symbolic glue synthesis, normalized coefficient independence, coordinate recovery, finite exact carrier equivalence, locked affine recovery, ternary word congruence and parent compatibility, glue word admission, residue-cylinder admission and exact projection. All 13 audited theorems use only standard Lean axioms, with no sorryAx or native computation axioms. Default integrated build: 473 jobs, exit 0 (105.17 s). Full affine closure of the glue word carrier, binding the determinant to the combined construction, and general Bareiss correctness remain open.
### Niemeier affine carrier closure (CP-R08)

Five additional theorems in `SignalY/NiemeierGlueBinding.lean`: `glue_third`, `residueWord_coords`, `residueWord_third`, `glue_word_closed`, `glue_hull_identity`. The original glue carrier is closed under affine movement and equals its affine hull. All five use only propext and Quot.sound. Integrated build: 473 jobs, exit 0, 67.02 s. This closes the affine closure obligation recorded in CP-R07; determinant dependency binding and general Bareiss correctness remain open.
### Niemeier normalized exact carrier (CP-R09.2–6)

Five additional audited theorems: `nonpivot_row`, `matrix_row_residue`, `rowSynth_residue`, `normalized_span`, `normalized_carrier_iff`. All 24 original rows have symbolic descriptions; normalized synthesis is equivalent to exact carrier admission, with uniqueness supplied by `rowSynth_independent`. Integrated build: 473 jobs, exit 0, 62.28 s. Explicit full matrix multiplication binding and combined determinant dependency remain open. No new native computation axioms or sorryAx.
### Chapter 3 translation periodicity and growth (CP-SY-AUD-004.60-67)

Native source: SignalY/AffineTranslationMovement.lean; Rust: rust/src/affine_movement.rs. 31 theorem declarations (including private helpers) compiled; inspected axiom reports use propext, Quot.sound and Classical.choice, without sorryAx. Local incremental Verify and StandaloneVerification: 475 jobs, successful; includes unrelated local Niemeier changes, not an independent verification of this public commit. Rust library regression: 128 passed, 0 failed, 1 ignored, exit 0 (61.00 s). Targeted exhaustive coverage: 7,381 originating pairs, 66,429 horizons and 323,847 prefix projection cases. R8: 353 pages, 348 original non-cover pages matched at reduced render resolution, 1,103 link destinations checked, 476 bookmarks. General characteristic formalization and formal Rust-Lean equivalence remain open.


### CP-R10: Matrix carrier and determinant binding

Nine additional binding theorems across core and Mathlib lanes (32 audited total). Exact normalized carrier is equivalent to synthesis by the original integer matrix. Shared rational conversion and Gram determinant transfer verified, exit 0, 22.20 s. Existing seven native determinant certificates retained; no sorryAx. This binds the constructions to the same matrix, not a claim that determinant algebra requires all three lattices. General Bareiss correctness remains open.

### CP-SY-AUD-004.68 / 004.68.3 - independent baseline and structural Golay reduction

Independent detached worktree at `15405dc675080a8ad79aa4857088b310b283ac89`: clean `lake build Verify StandaloneVerification`, 475 jobs, exit 0 (736.27 s); `cargo test --locked --lib`, 128 passed, 0 failed, 1 ignored. R8 PDF blob identity verified. Revised `SignalY/Leech.lean` replaces the 4096-by-4096 native pair certificate with binary prefix induction from the existing 4096-by-12 basis certificate. Original theorem statement retained. Standalone module exit 0 (7.96 s); local incremental aggregate 475 jobs, exit 0 (87.83 s). These timings are different scopes and not a controlled speedup benchmark. Axiom reports retain the native basis certificate; no sorryAx reported. Unrelated concurrent lakefile/audit changes excluded from this commit; independent clean verification applies to the baseline, not the revised commit.

### CP-R11: Checked endpoint recovery

Recovered AuditCheckedEndpointSpec from the local workspace. Explicit Option constructor disjointness avoids reduction timeout while preserving the original statement. Standalone exit 0 (3.67 s); default incremental build exit 0 (477 jobs, 3.96 s). Standard axioms only for checked_endpoint_spec. Deprecated if_pos warning retained. All 176 local core/external module files accounted for; historical standalone name coverage is not statement equivalence.


### CP-R12: Rust mathematical source recovery

Recovered affine_occurrence, affine_ternary_rule and affine_witness_admission without replacing affine_movement. Targeted regression: 52 passed, 0 failed. Full cargo test: 140 passed, 0 failed, 1 ignored (ternary_multi_published_count), exit 0, 51.96 s test runtime. Existing Lean admission and ternary rule contracts identified; full implementation correspondence, occurrence and orbit formal coverage remain open. Ten executable utilities excluded pending classification.


### CP-R13: Original ternary and occurrence proof recovery

Recovered 29 ternary and 12 occurrence Lean modules, byte-identical to the local candidate sources (41 SHA256 matches). Registered all in StandaloneVerification. Default lake build: 559 jobs, exit 0, 40.18 s process runtime. Recovered printed axiom receipts contain no sorryAx or native_decide flags; existing native certificates elsewhere remain. Formal counterparts for Rust occurrence and orbit operations are present; machine-integer implementation equivalence and independent duplicate identity remain separate obligations.

### Occurrence machine arithmetic contract (CP-R14)

`AuditOccurrenceMachine.lean` adds twelve checked theorems for signed 64-bit coordinates, signed 128-bit differences and checked reconstruction, including exact admission, rejection and the combined arithmetic gate. All twelve printed axiom receipts use only standard Lean axioms. The local integrated build passed 565 jobs (including concurrent affine growth work). This is a source-aligned mathematical contract for `rust/src/affine_occurrence.rs`, not a proof of Rust execution semantics, allocation, or independently identified duplicate occurrences.

## CP-SY-AUD-004.69-70 — Anchored affine growth (R9)

Native modules: SignalY/AffineStageGrowth.lean (13 declarations, including private helpers) and AuditAffineGrowthBasis.lean (7 declarations). Formal results include stage projection, residue compatibility, finite and relative saturation, anchored independent basis, exact hull cardinality and the dimension-adjusted saturation bound. New theorem axiom reports contain only propext, Classical.choice and Quot.sound as needed. Local incremental Verify and StandaloneVerification: 563 jobs, exit 0, 68.33 s. Rust affine_stage_growth: 522 seeds, 2982 stages, 8919 prefix projections; 2 targeted tests passed. Full library regression: 142 passed, 0 failed, 1 ignored, exit 0, 32.68 s. R9: 358 pages; 352 original non-cover pages matched at reduced render resolution; 1103 links retained; 481 bookmarks. Five new Chapter 3 pages visually inspected; stray cover fragment removed. Formal Rust-Lean equivalence remains open. These are local checkpoint receipts, not independent clean verification of the publication commit.

## CP-R15: Windows verification infrastructure

Ten recovered Rust executables build successfully. Trusted-local smoke intake and Lean check exited 0; theorem indexing retained REVIEW, and the affine-priority route unit test passed. Dependency refresh recovered 2439 edges and 23 indexed routes from advance_locked. See [verification tools](rust/VERIFICATION-TOOLS.md). Runtime receipts are local; these checks do not establish formal Rust semantics or cross-platform compatibility.

## CP-R16: Setspace analytical source recovery

Recovered 69 original analytical Lean modules into verification/mathlib, with 69/69 SHA-256 source matches and successful sequential compilation of every module. Inspected 176 printed theorem axiom receipts (standard Lean axioms only). The dependency chain includes trace, multiplicity, field, Gram, spectral, boundary and master infinite constructions. The PowerShell build registration covers all 69 modules. This is source recovery and compilation evidence, not a proof of manuscript-wide equivalence or a fresh-install reproduction. Minor linter warnings remain.

## CP-R17: Behavior lattice and ternary residue recovery

Recovered AuditBehaviorLattices, AuditTernaryOrbit and AuditTernaryResidue with original statements retained; obsolete Connected import replaced by Coordinates. Standalone compilation exited zero in 11.27 seconds, with eleven printed axiom receipts using only standard axioms or none. Default incremental build exited zero in the 577-job working graph, including concurrent affine development. Full-index injectivity and proper-residue collisions are distinct verified obligations. One unused hypothesis warning remains.

## CP-R17: General determinant bridge recovery

NiemeierDeterminantBridge.lean retains the original general affine determinant transformation and determinant-one theorem (22.58 seconds, exit zero, standard axioms). NiemeierDeterminantRecovery.lean binds both structural and integer synthesis matrices to that bridge (42.21 seconds including dependency recompilation, exit zero). Concrete receipts inherit six native computational certificates. The superseded Bird determinant experiment is not migrated; array conversion and general Bareiss correctness are separate obligations. After building the existing Mathlib dependencies, compile NiemeierDeterminantBridge.lean to its olean, then NiemeierIntegratedCarrier.lean to its olean, then check NiemeierDeterminantRecovery.lean with the existing lane LEAN_PATH.

## CP-SY-AUD-004.72-76 - Exact affine saturation (R10)

Native modules: SignalY/AffineHorizon.lean, SignalY/AffineWitnessTree.lean and AuditAffineBalancedGrowth.lean (80 new verified theorem declarations including private helpers). Exact saturation iff D(S,A) <= 2^t; minimal independent seed iff 2d <= 2^t; locked projection preserves ordered witnesses and cannot increase the displacement budget or horizon; projected residue saturation has the same threshold. New theorem reports use only propext, Classical.choice and Quot.sound as needed. Original incremental aggregate receipt: 571 jobs, exit 0, 77.03 s; revalidated against parent 32b9fd1: 577 jobs, successful incremental build. Rust affine_horizon: 8 targeted tests passed, 522 seed comparisons, 1,554 default projections, 2,317 explicit anchors, 6,937 locked projections (3,226 nonfirst anchors), 27,338 residue threshold comparisons. Full library regression: 150 passed, 0 failed, 1 ignored, exit 0, 46.57 s. R10: 367 pages, 9 Chapter 3 pages inserted, 357 original non-cover pages render-identical at half scale, 1,103 existing links retained with zero target mismatches, 490 bookmarks; revised cover and all nine new pages visually inspected. Formal Rust-Lean implementation equivalence, independently identified duplicate occurrences, and manuscript completeness for separately committed Setspace and behavior-lattice developments remain open. Legacy warnings and native computation dependencies are not removed by this checkpoint.

## CP-R17: Historical axiom coverage

AuditHistoricalAxioms consolidates 247 unique historical axiom queries from VerifyAxioms and AuditGeneralMovementNeutral. All 247 returned receipts, standalone exit zero in 3.85 seconds; no sorryAx or native_decide reported in this audit. Registered in StandaloneVerification; incremental default build passed. Four API discovery probes excluded because they contain no mathematical declarations. Reference resolution is not historical statement equivalence.

## CP-R18: Historical affine definitional equivalence

Compared against Birdie commit 31c0a63a8f034391b4c7f93b712d62d0c2e87ed9. MigrationEquivalence now proves affine_third_preserved, affine_closed_preserved and affine_hull_preserved by rfl, with no axiom dependencies. All six migration equivalence receipts returned in 3.97 seconds, exit zero; incremental default build passed. This certifies these definitions, not every historical theorem statement.

## CP-R18: Connected decomposition and lattice source identity

Birdie 31c0a63a8f034391b4c7f93b712d62d0c2e87ed9 Connected.lean and the ordered Domain, Recovery, Coordinates, Projection, Movement, Tetracode, Elements modules have 198 normalized substantive lines each, ordinal identical after removing import/open directives and blank lines and trimming trailing whitespace. This preserves source bodies, not a separate elaborated-expression comparison. ResidueCylinder, ExactSubset and CylinderConnection have identical historical/current Git blob IDs. Historical axiom coverage and current build receipts remain separate evidence.

## CP-R18: Historical inverse-check equivalence

MigrationEquivalence.inverse_check_preserved proves equality for every Nat row index between the historical gram24 check and the current explicitGram check by rewriting original_gram_binding. Lean exit zero, 3.83 seconds; inherits the existing native certificate for original_gram_binding, with no new native certificate or sorryAx. Incremental default build passed.

## CP-SY-AUD-004.78: Complete Setspace master identity

SetspaceMasterComplete.lean proves multiplicity_absolute, character_absolute, master_hasSum, master_summable and master_identity under the stated strip and absolute convergence conditions. Standalone Lean exit 0, 36.00 s; five standard-axiom receipts, no sorryAx or native certificates. The existing 69-module analytical chain is preserved; the build script registers the new terminal module as number 70. This proves the ordered infinite master bundle identity in its convergence domain, not analytical continuation or a zeta zero-location theorem. Full script rerun and manuscript integration remain open.

CP-R19: inverse_check_preserved now rewrites all_gram_rows instead of original_gram_binding. Standalone Lean exit zero in 3.64 seconds; standard axioms only. The separate experimental Bareiss trace failed its bounded kernel reduction checks and is not integrated. The original native elimination certificate remains unchanged.

## CP-SY-AUD-004.79: R11 manuscript integration

R11 adds twelve pages: 3-BR-1--2, 7-DB-1, and 7-SS-1--9. Total 379 pages, 502 bookmarks, 1103 retained links with no target mismatch, 366 original non-cover pages render-identical at half scale. Revised cover and all new pages reviewed in rendered contact sheet. Source correspondence reflects the inspected 69 recovered analytical modules and five checked master theorems in module 70, plus recovered behavior and determinant proofs. The complete Setspace residue-cylinder dependency, full 70-module rerun, formal Rust-Lean equivalence, and manuscript-wide claim certification remain open. No new aggregate Lean/Rust count is claimed. PDF SHA256 41A2B211908F298B180612133E445D54A231F93D13FD266B7638D7B756947F80.

CP-R19.17: NiemeierEliminationTrace proves gram24_elimination_kernel through 23 retained transitions, each with exact divisibility, successor equality and symbolic transport. Standalone Lean exit zero in 13.52 seconds; axioms propext, Classical.choice, Quot.sound only. This is a concrete Bareiss evaluation certificate, not a general Bareiss correctness theorem. The historical native certificate is retained for compatibility.

## CP-SY-AUD-004.80: Setspace adaptive residue representation

SetspaceResidueBinding and SetspaceResidueComplete prove 20 theorems linking exact divisor/depth carriers, centered logarithmic displacement, nested ternary cylinders, finite observations and the infinite master identity. Every positive index n retains an admissible resolution k(n) with n < 3^k(n); the explicit schedule k(n)=n+1 exists. The master terms are unchanged, hence the complete identity transfers under the original convergence conditions. Combined verification of these two modules and SetspaceMasterComplete exited 0 in 77.61 s with 25 standard-axiom receipts and no sorryAx or native certificates. Modules 71 and 72 are registered. This proves representation compatibility, not necessity of residue arithmetic or arbitrary coarse-residue recovery. Full 72-module rerun and manuscript integration remain open.

## CP-SY-AUD-004.81: Minimum residue resolution and decoded analytical recovery

SetspaceResidueMinimum, SetspaceResidueSubset, SetspaceResidueSubsetMinimum and SetspaceResidueDecoded establish 30 theorems. Bounded-carrier injectivity holds iff n < 3^k; the exact finite subset has its own least separating resolution, with a collision witness at every smaller level. The option-valued decoder recovers admitted indices and rejects absent residues. Decoded character, depth observation and infinite master identity follow under the existing analytical convergence conditions. Standalone checks exited 0 in 169.12, 23.62, 25.60 and 24.52 s respectively, with only standard axioms and no sorryAx or native certificates in 30 receipts. Modules 73--76 are registered. Exact subset retention is a prerequisite, so no total-storage optimality, executable Rust equivalence or indispensability of residue arithmetic is claimed. Full 76-module rerun and manuscript integration remain open.

## CP-SY-AUD-004.82: Executable minimum residue codec

Rust setspace_residue implements bounded minimum and a minimum separating residue-to-origin dictionary for finite u64 subsets with u128 modulus arithmetic. Targeted regression: 3 passed, 0 failed, 0 ignored, 0.10 s test execution (6.29 s process); exhaustive 4096 subsets of 0..11, 1000 bounded indices, nested projections, membership rejection, empty/singleton/duplicate cases and u64 maximum. Full cargo test --lib: 153 passed, 0 failed, 1 previously ignored, 33.93 s test execution (34.30 s process), exit 0. The exact originating dictionary is retained; these are executable checks against the mathematical contracts, not a formal Lean-Rust equivalence proof or total-storage optimality result.

## CP-SY-AUD-004.83: Computable reference and machine arithmetic

SetspaceResidueExecutable, SetspaceResidueSearch and SetspaceResidueMachine add 15 checked theorems (4+3+8), with successful standalone checks in 153.69, 23.20 and 23.26 s and standard axioms only. The computable Lean decoder agrees with the classical specification under separation; bounded ascending search finds the exact minimum given sufficient fuel. Every u64 carrier has sufficient fuel 41, modulus fits u128, residue fits u64, and admitted recovery and absent rejection hold. The Lean reference uses list search and mathematical natural numbers. Rust dictionary refinement and formal Rust execution semantics are not proved by these results. Full 79-module rerun and manuscript integration remain open. Earlier linter-only warnings do not invalidate successful receipts.

## CP-SY-AUD-004.84: Dictionary reference and guarded originating membership

Two new modules establish nine theorems (5+4), standalone exit 0 in 25.50 and 25.89 s respectively, standard axioms only. Association-list lookup agrees with search and the classical decoder; separation gives functional residue keys; guarded encoding recovers admitted origins and rejects nonmembers even on residue collision. Cumulative CP81--84 residue theorem count: 54. Modules 80--81 registered. The abstract dictionary is not a formal verification of Rust BTreeMap implementation, and no new Rust regression is claimed in this checkpoint. Full analytical rerun and manuscript integration remain open.

## Cumulative Recovery 406-R12: published correction and status

The 382-page release adds the §3402 erratum, clarifies the two definitions in §7.333, and updates Setspace through CP-SY-AUD-004.84. Checked all 379 R11 page renders at 54 dpi: only the cover and five pages with linked notices differ. All six Draft 406 extract pages are also render-identical at 144 dpi. Retained all 502 existing bookmarks and all 1,100 non-cover link targets; replaced the three cover links and added seven new links. Re-ran the standalone §3402 counterexample (only propext). The 591-job Lean receipt is from proof branch b3fc63d, not this publication build; 162 Rust tests passed on the combined audit snapshot, one ignored. Full manuscript certification and formal Lean-Rust refinement remain open. [Errata and source](publications/406-R12-Errata.md). PDF SHA-256: bf1b486f00fff377ea8347b7a9e3775776c37bc848aa2eef3ae9610885835675.

## CP-SY-AUD-004.85: Finite analytical dictionary binding

SetspaceResidueDictionaryMaster: five theorems, standalone exit 0 in 25.77 s, only standard axioms. The dictionary reference preserves exact index, character, term and finite master sums under exact-carrier and u64 hypotheses. Cumulative CP81--85 residue theorem count: 59. Registered analytical modules: 82. No formal Rust refinement, unrestricted machine computation, full 82-module rerun or manuscript integration is claimed.

## CP-SY-AUD-004.86: R13 publication

R13 (383 pages) preserves R12 corrections and appends finite dictionary recovery on p. 383. Builder exited 0 in 6.62 s; all 381 non-cover R12 page renders match at 54 dpi, non-cover links and 506 bookmarks preserved, new cover and supplement visually inspected. PDF SHA-256: 11D86F85E6E95EA7D438F62ACB05886F531AED62F1588E069840ACBCD5F44345. [Publication notes](publications/406-R13-Notes.md). No additional theorem or regression receipt is claimed.

## Cumulative Recovery 406-R14: integrated center correspondence

Integrated revision `e096ca65c73b4651a6e958f9fca16cac2e9c16e7` merges the center proof branch and retains R13's finite dictionary supplement. `lake build Verify StandaloneVerification`: 595 incremental jobs, exit 0. `cargo test --locked --release`: 164 passed, zero failed, one previously ignored (whole integrated Rust tree). New center axiom receipts contain only standard Lean axioms. The result is the first- and second-center classification on the concrete finite row-residue matrix carrier. The optional 82-module analytical rerun, general higher centers and formal Lean-Rust refinement remain open. See [claim-to-theorem ledger and scope](publications/406-R14-Verification.md). PDF SHA-256: cc4e2a8e0947d3d361b38330ccd2983d3979bfccfc7fb9463a0bdae7cc2ed59b.

## Ternary rule count: enabled in the default Rust regression

The published count remains **79,359,764** for connected rules with two input and three output triples, modulo endpoint relabeling and input/output block permutation. The previous canonical exhaustive enumerator took 48.92 s in a standalone release run and had been ignored in the default suite. It remains callable as `count_exhaustive`. The default `count` now counts fixed partitions for the six permutation types and applies Burnside's lemma. Connectivity is imposed by Möbius inversion over the five triple blocks; inclusion-exclusion enforces overlap of the two inputs. The regular regression checks the full ternary count and uses independent exhaustive enumeration for arities one and two. Those two release tests finished together in 0.04 s; the full main Rust suite passed **166 tests, zero ignored**. This is exact executable evidence, not a Lean proof of the counting algorithm.

## CP-SY-AUD-004.87: Ordered occurrence identity and historical replay

Eight registered standalone Lean modules establish 35 theorems with standard axioms only: independent binary occurrence IDs, affine recovery, exact admission, mod-3 projection compatibility, historical nonreuse, ordered receipt generation, guarded single-step correspondence and arbitrary finite replay recovery. The replay theorem is conditional on successful execution; receipts retain the full surviving prefix and suffix and prior ordered IDs. Rust occurrence_identity uses u64 IDs, i64 endpoints and i128 displacement. Targeted regression: 3 passed, 0 failed, 4096 replacement cases, 25 endpoint pairs and 256 consecutive replacements. Integrated commit b888dd0: incremental lake build Verify StandaloneVerification exited 0 in 75.14 s (611-job graph); cargo test --lib exited 0 in 46.24 s, 158 passed, 0 failed, 0 ignored (41.39 s tests). Separate integration tests and analytical mathlib targets were not rerun in this checkpoint. No formal Rust refinement, generalized endpoint arity, minimal receipt storage or full manuscript certification is claimed. R14 remains unchanged by this source checkpoint.\n

## CP-SY-AUD-004.88: R15 manuscript integration

384 pages; all 382 R14 non-cover pages render-identical at 54 dpi, non-cover links and 507 bookmarks retained. New cover and p. 384 visually inspected. SHA-256 f7f1536e79dd37916c531cdafcf431ed7df170b758513e8508c030d1eb8a6161. [R15 ledger](publications/406-R15-Verification.md). No additional proof receipt claimed.
