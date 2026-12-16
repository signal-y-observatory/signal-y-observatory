# Signal Y — Research publication

- [Reading edition based on R82](SignalY-Reading-Edition.pdf), 59 pages. This is the shorter editorial route, not the current proof draft. The [source locator](SignalY-Reading-Source-Locator.tsv) maps the original source bookmarks to the nearest reading section.
- [Current proof manuscript: Nested Relations Through Quantum Geometry](SignalY.pdf), 406-R130, 519 physical pages. [Start with the reader path on physical page 2](SignalY.pdf#page=2), or jump directly to [discrete-ball construction on physical page 79](SignalY.pdf#page=79). This is a working draft, not a manuscript-wide verification claim.
- [Reading edition evidence index](READING-EDITION-EVIDENCE.md): the stable destination for proof links from the reading edition.

Formal definitions and proofs are maintained in [SignalY](../SignalY/) and [Audit.lean](../Audit.lean).

## Proof update rotation

1. Replace the current proof manuscript at `publications/SignalY.pdf` when a new proof-manuscript pass is published. Keep the source revision, manuscript section, and proof receipt together.
2. In the same commit, add or update the corresponding entry in `publications/READING-EDITION-EVIDENCE.md`. Record the exact declaration or bounded test, where to find its source, and its scope. Check the PDF page targets and any README version labels.
3. Leave `publications/SignalY-Reading-Edition.pdf`, its cover, and its source locator unchanged for link-only updates. Replace them together only for a new editorial edition. The locator refers to the fixed R82 source pagination; new editions of the proof manuscript must not silently reassign those locators.
4. Keep the dashboard out of GitHub. Share any dashboard updates privately.
5. Verify that both stable PDF paths and the evidence index link open from the repository. Historical proof and regression counts are not promoted to a current build claim.

## License

Copyright © 2026 James. The Signal Y research manuscript is licensed under the Creative Commons Attribution 4.0 International license (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/. Supporting software and Lean source files remain under the repository MIT License. Third-party material is excluded where separately credited. The manuscript is preliminary and continuously updated.
