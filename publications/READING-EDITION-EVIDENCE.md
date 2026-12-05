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
| §3402 · Scope correction | p. 380, applied to the preserved extract | The unrestricted implication is false. Read the off-diagonal restriction alongside the proof. |
| Chapter 7 · Setspace | pp. 330–338 and 382–383 | The divisor and convergence identities and the bounded dictionary are separate from the center argument and do not establish a Rust refinement. |
| Chapters 8–9 · Modeling and evidence | pp. 339–366 | Physical examples are applications with supplied assumptions, not independently certified empirical claims. |

Download the proof PDF and open its attachments panel for the three standalone sources. The standalone receipts name the local source baseline they were checked against; they do not assert that every later manuscript declaration is integrated into the current public Lean build.

## Identify this source edition

- Proof manuscript: 461 physical pages, Cumulative Recovery 406-R82. SHA-256: `061d5f2d351a99e70a8ffc3bb95bb70ae00785374e00efa84353da5c59cc3052`.
- Public reading edition: 59 physical pages. SHA-256: `2c406cc4936bdd5b595d7d5abd06e50479c57afd9724645dd534785a46650e53`.
- R65 integrated build and regression counts are dated separately in the [R65 ledger](406-R65-Verification.md). No whole-repository build or formal Rust refinement was performed by publishing these PDFs.

For the recurring publication checklist, see the [proof update rotation](README.md#proof-update-rotation).
