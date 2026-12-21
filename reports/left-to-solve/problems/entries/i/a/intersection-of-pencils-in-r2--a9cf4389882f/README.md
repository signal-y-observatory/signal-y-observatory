# Intersection of pencils in the plane

## Original question

- [Original source](https://mathoverflow.net/questions/73734)
- [Catalog statement and accepted proof](https://lefttosolve.com/p/mo-73734)
- [Pinned catalog Lean statement](https://github.com/lefttosolve2/open-math-agents/blob/3211839da681b6e2eb741bb15065194e640d95f4/statements/mo-73734.lean)

Do 9n pencils with noncollinear centers and at most n lines each have only O(n) common points?

## Affine shape

**Shape:** Line incidence. Choose the line joining two centers. Away from it, two distinct line readings identify at most one common point. On it, use the pencil centered off that line.

## Current checkpoint

- **Distinct centers:** The catalog has an accepted linear bound. Its review against the original statement is separate.
- **Centers may repeat:** [Lean](RepeatedCenters.lean) constructs a counterexample to every proposed linear constant. The centers are still not all collinear.
- **Elementary affine count:** [Lean](PencilSplit.lean) checks a quadratic upper bound of n² without requiring all labels to have distinct centers.

[Proof notes and replay](PENCIL-SPLIT.md). No result here was submitted to Left to Solve.
