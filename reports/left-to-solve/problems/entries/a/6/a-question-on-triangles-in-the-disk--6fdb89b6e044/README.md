# A question on triangles in the disk

## Original question

- [Original source](https://mathoverflow.net/questions/344268)
- [Catalog statement and evidence](https://lefttosolve.com/p/mo-344268)
- [Pinned catalog Lean statement](https://github.com/lefttosolve2/open-math-agents/blob/3211839da681b6e2eb741bb15065194e640d95f4/statements/mo-344268.lean)

## Affine shape

Reviewed against the original statement.
**Shape:** Affine configurations with metric constraints.

[Shape notes](../../../../../affine-audit/bulk-statements/METRIC-BATCH.md).

## Current checkpoint

**Lean checked the original angular ratio.** [Proof notes](ANGULAR-PROOF.md) · [Lean source](DiskAngle.lean). The proof works for all points of the triangle except the anchor 1, where the denominator is zero. It uses the principal argument with arg 0 = 0.

This is a separate result from the catalog's checked chord-length inequality; no catalog status was changed.

## Next checkpoint

No open proof step for this angular inequality. Any catalog submission is separate.
