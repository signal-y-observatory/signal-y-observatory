# Signal Y — Research publication

- [Whole-manuscript reading edition](SignalY-Reading-Edition.pdf), 59 pages. The [source locator](SignalY-Reading-Source-Locator.tsv) maps the original source bookmarks to the nearest reading section.
- [Current proof manuscript](SignalY.pdf), Cumulative Recovery 406-R82, 461 physical pages. This is a working draft, not a manuscript-wide verification claim.
- [Reading edition evidence index](READING-EDITION-EVIDENCE.md): the stable destination for proof links from the reading edition.

- [Signal Y system dashboard](proof-progress.svg): the full system overview, with checked work and one unchecked next obligation.

Formal definitions and proofs are maintained in [SignalY](../SignalY/) and [Audit.lean](../Audit.lean).

## Proof update rotation

1. Replace the current proof manuscript at `publications/SignalY.pdf` when a new proof-manuscript pass is published. Keep the source revision, manuscript section, and proof receipt together.
2. In the same commit, add or update the corresponding entry in `publications/READING-EDITION-EVIDENCE.md`. Record the exact declaration or bounded test, where to find its source, and its scope. Check the PDF page targets and any README version labels.
3. Leave `publications/SignalY-Reading-Edition.pdf`, its cover, and its source locator unchanged for link-only updates. Replace them together only for a new editorial edition. The locator refers to the fixed R82 source pagination; new editions of the proof manuscript must not silently reassign those locators.
4. Regenerate the full system dashboard for every proof bundle push, including proof-source-only bundles. Use the steps below. Do not embed the card as a banner in the main README.
5. Verify that both stable PDF paths and the evidence index link open from the repository. Historical proof and regression counts are not promoted to a current build claim.

### Update the full system dashboard

1. Stage the canonical manuscript and any changed Lean or Rust proof sources. Edit
   `publications/proof-progress.json`: set a new checkpoint ID, the revision, a title,
   two checked lines, a proof receipt locator, and exactly one next obligation.
   State only what was checked. Use an empty box for the next step.
2. Run `python3 publications/tools/proof_progress.py stamp`. Stage both
   `publications/proof-progress.json` and `publications/proof-progress.svg`, and commit
   them with the proof bundle. The script binds the dashboard to staged proof files.
   The original 1500 × 500 overview artwork is embedded and hash-locked; the
   renderer changes only the revision and Research Status panels. Do not
   redraw the system panels or carry forward stale verification counts.
3. Before pushing, fetch `origin/main` and run
   `python3 publications/tools/proof_progress.py check --before origin/main --after HEAD`.
   The **Proof progress image** Actions check repeats the check on pushes to main and
   pull requests targeting main. A documentation-only push verifies the existing dashboard without inventing a new checkpoint.
   This guards publication consistency; it does not rerun Lean or Rust or turn an
   Actions failure into branch protection.

## License

Copyright © 2026 James. The Signal Y research manuscript is licensed under the Creative Commons Attribution 4.0 International license (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/. Supporting software and Lean source files remain under the repository MIT License. Third-party material is excluded where separately credited. The manuscript is preliminary and continuously updated.
