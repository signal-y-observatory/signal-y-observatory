# R130 proof links

[Open the R130 proof manuscript](../SignalY.pdf). Use the **LEAN** margin links to find the checked declarations and their scope. The 509-page R130 baseline is retained byte-for-byte at the start of the PDF; the incremental proof-link edition has 519 physical pages. The reading edition is unchanged.

Only the two external source line-range ends on physical pp. 510 and 512 changed in the link audit. The original 519-page proof-link file is preserved as the byte-for-byte prefix of the link-audited copy.

These ten standalone supplements are also embedded in the PDF. Their receipts distinguish native Signal Y dependencies pinned at `2adb1081dd8caa84802fc35c2f1c1cc8473a8f1b` from the supplements that use Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. They were checked with Lean 4.36.0 at trust level zero. This is a claim-to-proof update, not a declaration of whole-manuscript coverage, default Lake target admission, or Lean–Rust implementation equivalence.

Current 519-page PDF SHA-256 (reader-path update): `6c6ee9b16a637383b8bf1029a5bb9caa5a7c11e7864da7aa1722e5667bfb4ab9`

Prior 519-page link-audited PDF SHA-256 (standalone replay baseline, preserved as a byte prefix): `919135cbde9b3acc6d9fa7513d570ab5610e0bc0cbba7063803c7915326f0c19`

December 11 replay: all ten attached sources checked again with Lean 4.36.0 at trust level zero: six native, three Mathlib, and one with both dependency sets. The targeted native import build completed 103 jobs. The [declaration-level replay receipt](standalone-replay-2026-12-11.json) records both the embedded source digest and the Windows checkout digest (only line endings differ). This rerun is standalone; it does not recheck the 519-page manuscript as one theorem, integrate these supplements into the default build, or rerun Rust.

| Exact embedded source | SHA-256 |
| --- | --- |
| [ManuscriptR130Section210Quotients.lean](ManuscriptR130Section210Quotients.lean) | `91e8a3831ce2976478d70333be732f6e450e1c5dc6d2d6f019b8548e1e8f2849` |
| [ManuscriptR130WordBoundary.lean](ManuscriptR130WordBoundary.lean) | `355219111876af857ded55cdf7bf0fa4493392157dea9e2c25c88eb60ffb7df1` |
| [ManuscriptR130RuleOrbits.lean](ManuscriptR130RuleOrbits.lean) | `58f033e0d5fa491d0ae92985ba6ce08941d6466f7dd8c7a3da5f17abbd34cfac` |
| [ManuscriptR130HullGrowth.lean](ManuscriptR130HullGrowth.lean) | `ed9ee42e504660b04ee9134e128d7fc6ed0e350b3fb35c0b5a5e1d291cb40ffa` |
| [ManuscriptR130DirectionRank.lean](ManuscriptR130DirectionRank.lean) | `6a0fb79bd88c341d05163529b070d9e7afe3538cd12697f1bc91601afc7fe0bd` |
| [ManuscriptR130Reachability.lean](ManuscriptR130Reachability.lean) | `e3b2476d73965bd144f991ffd4cb7eb73c8131e34639dbcdd0b44bb9660222d5` |
| [ManuscriptR130RuleOrder.lean](ManuscriptR130RuleOrder.lean) | `37f45e47ab45107fdef9d58717ec80a9e9665c97a51e392a4cfdac146b212963` |
| [ManuscriptR130Stability.lean](ManuscriptR130Stability.lean) | `2e2f91ae4800f6d817b49bbfd87717e24df181bb6ac953c7a4a3bdd070f7fb9f` |
| [ManuscriptR130SharpTransient.lean](ManuscriptR130SharpTransient.lean) | `798ba2aa0e0c18787758d48954d0d0337cbd68237e94fa65cc3dd2be11a4c2a0` |
| [ManuscriptR130OrbitSignature.lean](ManuscriptR130OrbitSignature.lean) | `fd907dec0d8ec84e844ffc3b7e9f77b93f6080508c25fd7b36ab75020f401cc3` |
