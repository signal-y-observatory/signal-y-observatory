# Signal Y 406-R15: ordered occurrence recovery

[Working draft (384 physical pages)](SignalY.pdf). CP-SY-AUD-004.87, pinned source revision [c3f1ee2](https://github.com/signal-y-observatory/signal-y-observatory/commit/c3f1ee288d4ac98fa11200c5093bc781d541511b).

| Physical page | Claim | Lean evidence |
| --- | --- | --- |
| 384 | Independent IDs, affine shape recovery and mod-3 projection | AuditOccurrenceIdentity.lean: affine_recovery, duplicate_distinction, replacement_projection |
| 384 | Exact admission and historical nonreuse | AuditOccurrenceIdentityGate.lean, AuditOccurrenceIdentityHistory.lean, AuditOccurrenceIdentityHistoryGate.lean: replacement_unique, advance_valid, guarded_reuse_rejected |
| 384 | Automatic ordered receipts and exact reversal | AuditOccurrenceIdentityBackward.lean, AuditOccurrenceIdentityReceipt.lean, AuditOccurrenceIdentityRoundtrip.lean: makeReceipt_exists, generated_roundtrip |
| 384 | Arbitrary finite successful replay | AuditOccurrenceIdentityReplay.lean: replay_roundtrip, replay_valid |

35 checked declarations in eight registered modules; standard axioms only. Integrated incremental Lean build: 611 jobs, exit 0, 75.14 s. Rust library regression: 158 passed, 0 failed, 0 ignored, 41.39 s test execution. Separate integration tests and analytical mathlib lane not rerun. The prior R14 combined regression is a distinct receipt, not superseded by a smaller-scope library count.

The receipt retains full ordered witnesses. Binary integer endpoints, u64 Rust IDs, i64 endpoints and i128 displacement. No formal Rust refinement, generalized arity, minimal storage or full manuscript certification claimed.

Preservation: exact R14 source SHA-256 cc4e2a8e0947d3d361b38330ccd2983d3979bfccfc7fb9463a0bdae7cc2ed59b; 382 non-cover pages render-identical at 54 dpi, all non-cover links and 507 existing bookmarks retained. New cover and p. 384 inspected. R15 SHA-256 f7f1536e79dd37916c531cdafcf431ed7df170b758513e8508c030d1eb8a6161. [Builder](tools/build_r15.py). [R14 center ledger](406-R14-Verification.md). [Full verification ledger](../VERIFICATION.md).