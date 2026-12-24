# 24-cell: recover the source after unfolding

Lean source: [`Cell24ChainRecovery.lean`](verification/mathlib/Cell24ChainRecovery.lean).

This extends the two-source check in [Signal Y](24-CELL-OVERLAP.md). It reconstructs a valid 14-facet chain matching the three published vertex sets and the fifth facet's origin condition in [Devadoss, Harvey and Richter, §§2.2–2.3](https://arxiv.org/html/2608.30285v1#S2.SS2). The intermediate placements are reconstructed, not copied from an unpublished table. We do not claim uniqueness of the chain under these conditions.

The reading is **(−20, 64, 448)** in the paper's matrix coordinates, or **(−5, 16, 112)** after dividing by four. The matrix and the convex combination agree; the displayed triple below the matrix does not.

| Facet in the reconstructed chain | Original point in four dimensions | Membership |
| --- | --- | --- |
| 1 | (−214/243, 2, 16/243, 224/243) | Strictly inside |
| 14 | (0, 0, −2, 2) | Vertex |

No other facet in this reconstruction contains the reading. Forgetting the facet tag leaves two sources. Retaining either supported tag determines one source. The two sources use different affine maps; the collision is not evidence that one linear map killed their difference.

## How the source is recovered

Each facet is a center plus three orthogonal half-axes. In the displayed coordinates each half-axis has squared length 729. Subtract the chart center, take the dot product with each half-axis and divide by 729. The resulting three coefficients locate the reading in that chart. It lies in the closed octahedron exactly when the sum of their absolute values is at most one. Use the same coefficients on the original four-dimensional half-axes to recover the source.

The file checks the facet vertex sets against the 24-cell, the distinct facet tags, all 13 triangular hinges, agreement on each hinge's three vertices, the adjacent placements by reflection, and the matching published placements and fifth center. The inverse calculation ranges over arbitrary rational coefficients, not sampled points. The same orthogonal-basis calculation over the reals forces the listed rational coefficients; the Lean file does not import a formal real-number model.

## Why the intermediate placements matter

The proof also checks a separate valid chain that matches the first, second and last published vertex sets but not the fifth-center condition. That chain has four facet tags at the same reading, not two. Three of those tags refer to the same original vertex. So the three published vertex sets alone are insufficient to determine the list of tagged sources.

This is a recovery proof for one specified reading in one reconstructed chain, with an explicit comparison chain. It is not a proof about every point or every unfolding, and the fact that the 24-cell has overlapping unfoldings is prior work.

Run: `lean --trust=0 verification/mathlib/Cell24ChainRecovery.lean` (Lean 4.36.0).
