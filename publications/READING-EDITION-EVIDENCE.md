# Signal Y reading edition evidence index

[Reading edition (59 pages)](SignalY-Reading-Edition.pdf) · [Current proof manuscript (PDF)](SignalY.pdf) · [Source locator](SignalY-Reading-Source-Locator.tsv)

The short edition is stable while this index tracks proof-manuscript updates. Source page numbers in the reading edition point to the fixed 461-page R82 source, not to an arbitrary later revision. This is an evidence map, not a claim that every statement has been verified.

## Current evidence

| Reading topic | Proof manuscript locator | What the evidence checks |
| --- | --- | --- |
| §7.317 · Backward additive recovery | §7.317, p. 297; receipt and embedded `SignalYBackwardAdditiveRecovery.lean`, p. 461 | An observed sum and one addend determine the other word at retained precision. Recovery uses the same carry law and commutes with truncation; it does not recover an arbitrary unbounded integer. |
| §7.318 · Positional affine boundary | pp. 297–299; receipt and embedded `SignalYPositionalBoundary.lean`, p. 459 | On the ternary word carrier, exactly the highest-digit shifts preserve the coordinatewise affine operation at positive width. The preserving shifts act trivially after strict truncation. |
| §7.319 · Indexed convolution | §7.319.1–2, p. 301; receipt and embedded `SignalYIndexedConvolution.lean`, p. 460 | The indexed sum agrees coefficient by coefficient with the existing recursive convolution, including the zeros outside support. |
| §§7.319–7.334 · Residues and center development | Receipts pp. 390–458 | Exact-lift, fiber, observation, and center statements under their stated hypotheses. These are separate claims; the twelve historical finite Python cases are not a proof chain. |
| §7.336 · Concrete all-depth correspondence | pp. 384–389; [Lean source on the public base](../SignalY/AllDepthCenter.lean) | Group and Lie upper centers agree at all depths for the admitted concrete row-residue matrices. Independent abstract cyclic-sum transport is separate. |
| §7.318.4 · Exact quotient transfer | p. 462 | The retained quotient and its stated truncation maps agree under the hypotheses in the standalone receipt. |
| §§7.336.5–6 · Abstract cyclic-sum and scalar layers | pp. 463–466 | Checked reconstruction, transport, scalar decomposition, and exact scalar-class comparison under the hypotheses of each receipt. |
| §§7.336.5–6 · Canonical scalar residue | [Lean source](SignalYCanonicalScalar.lean); receipt p. 467 | `canonical_scalar_eq_iff`, `canonical_scalar_exists_unique`, and `canonical_scalar_saturates` identify and recover the unique bounded representative for either sign of a nonzero base and prove it is zero at saturation. This does not certify the representative as an admissible decomposition witness. |
| §§7.336.5–6 · Scalar projection across depths | [Lean source](SignalYScalarProjection.lean); receipt p. 468 | `canonical_scalar_project`, `canonical_scalar_project_compose`, and `scalar_class_coarsens` show that projection agrees with direct reduction, composes through increasing depths, and preserves class equality. The later residue does not recover the earlier residue on its own. |
| §§7.336.5–6 · Scalar lifts and witness recovery | pp. 469–489 | Finite lifts, retained checkpoints and their order, compatibility, and a certificate for the first failed edge or a compatible history. |
| §§7.336.5–6 · Fixed-width checker and checked arithmetic | pp. 490–505 | Standalone Lean proves properties of the modeled gate, scan, and reconstruction. The Rust crate candidate matched the 26 shared boundary rows; the candidate patch and receipts are embedded. |
| §§7.336.5–6 · Rust loop state and iterator contracts | pp. 506–507 | Lean relates the source-shaped loop to the checker and states index and reverse-fold bounds under explicit assumptions. This is not a verified translation of Rust. |
| §§7.336.5–6 · Direct Rust verifier receipts | pp. 508–509 | R129 reports bounded call safety on original Rust. R130 checks three small output harnesses on a separate layout-annotated candidate; broader solver runs returned no verdict. Both layouts matched the independent native oracle on the bounded 528,416-row replay. These are not unbounded Rust equivalence or an output proof for the original layout. |
| §3402 · Scope correction | p. 380, applied to the preserved extract | The unrestricted implication is false. Read the off-diagonal restriction alongside the proof. |
| Chapter 7 · Setspace | pp. 330–338 and 382–383 | The divisor and convergence identities and the bounded dictionary are separate from the center argument and do not establish a Rust refinement. |
| Chapters 8–9 · Modeling and evidence | pp. 339–366 | Physical examples are applications with supplied assumptions, not independently certified empirical claims. |

Download the proof PDF and open its attachments panel for the standalone sources. The standalone receipts name the local source baseline they were checked against; they do not assert that every later manuscript declaration is integrated into the current public Lean build.

## Publication audit

- The README presents the cognitive and language motivation. The three-lattice architecture and the eventuality workflow define the recovery task; they do not claim a neural mechanism.
- The proof manuscript retains R89's body and receipts and adds 41 pages. The cover and the p. 468 navigation link were updated. Local machine paths in embedded logs were normalized for publication; verdicts and proof sources were retained.
- The reading edition and its source locator are unchanged. Its in-PDF links point to this index so readers can reach the new receipts without changing the stable edition's pagination.
- The historical tests and bounded verifier receipts concern the revisions, domains, and harnesses they name. Publishing the PDF does not install the candidate checker in the public crate or change the public Lean build.

## Identify this source edition

- Proof manuscript: 509 physical pages, 406-R130. SHA-256: `2550d34b23d27ad55c89cf92ceb3dc92e6434d59c569bab13f3ab7ac2825820a`.
- Public reading edition: 59 physical pages. SHA-256: `2c406cc4936bdd5b595d7d5abd06e50479c57afd9724645dd534785a46650e53`.
- R65 integrated build and regression counts are dated separately in the [R65 ledger](406-R65-Verification.md). No whole-repository build or formal Rust refinement was performed by publishing these PDFs.

For the recurring publication checklist, see the [proof update rotation](README.md#proof-update-rotation).
