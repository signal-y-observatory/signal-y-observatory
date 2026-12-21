# Constructing an n-simplex at the border of an n-ball by orthogonal hyperplanes

## Original question

- [Original source and clarification](https://mathoverflow.net/questions/477283)
- [Catalog statement and evidence](https://lefttosolve.com/p/mo-477283)
- [Pinned catalog Lean statement](https://github.com/lefttosolve2/open-math-agents/blob/3211839da681b6e2eb741bb15065194e640d95f4/statements/mo-477283.lean)

## Affine shape

**Shape:** Affine configurations with metric constraints. The base segment and whether the two lines intersect are affine. The unit circle and its tangent rule are Euclidean.

[Shape notes](../../../../../affine-audit/bulk-statements/METRIC-BATCH.md).

## Current checkpoint

**Lean checked a counterexample to the original question.** The two antipodal unit points form a legitimate base segment, but the side lines are parallel and disjoint. A second example shows that a unique intersection need not produce a regular triangle.

[Proof notes](TANGENT-PROOF.md) · [Lean source](TangentSimplex.lean). This checks the original question directly; the catalog's existing result uses a different witness for the facet-set formulation.

## Next checkpoint

No open proof step for the original universal claim. Any catalog submission is separate.
