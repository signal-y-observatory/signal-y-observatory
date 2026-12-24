# Erdős Problem 506 — small n

## Original question

- [Original source](https://www.erdosproblems.com/506)
- [Catalog statement and evidence](https://lefttosolve.com/p/Erdos506.erdos_506.variants.small_n)
- [Pinned Lean statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/506.lean#L97)

[Parent problem](../../3/erdos-problem-506--3d1c620b110a/README.md). This is the restriction of the same extremal count to 4 ≤ n ≤ 393.

## Affine shape

Reviewed against the original statement.
**Shape:** Affine configurations with metric constraints.

[Existing shape notes or Lean work](../../../../../affine-audit/SHAPE-NOTES.md).

## Current checkpoint

The catalog accepted a finite algebraic sampling proof. Its finite search expression and the explicit numerical classification minimize the same set of attainable values. [The parent comparison](../../3/erdos-problem-506--3d1c620b110a/CircleMinimumComparison.lean) checks uniqueness of the common least value without evaluating the search, on the explicit hypotheses supplied by the external proofs. The exceptions n = 6, 7, 8 have values 8, 11, 17; otherwise the uniform formula in the parent applies.

The external [December 1 audit](https://isitsolved.com/journal/2612.00593/three-stale-lean-entries-the-erdos-506-circle-minima-and-the) reports the complete numerical certificate and its match to the small-range statement. The full source is not independently rebuilt locally. The original small-range question is a restriction of the parent, not a distinct unsolved problem.

## Next checkpoint

Retain the common parent proof area; reopen only on a specific source discrepancy.
