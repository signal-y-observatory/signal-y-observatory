# 24-cell unfolding overlap

For the full 14-facet reconstruction and exact source recovery, see [24-cell chain recovery](24-CELL-RECOVERY.md).

In the [published 14-octahedron chain](https://arxiv.org/html/2608.30285v1#S2.SS3), a vertex of the last unfolded octahedron lands inside the first. This is not a collision of two vertices.

The two source points in this example are:

- The point of the first facet with numerator **(−214, 486, 16, 224)** and denominator **243** in the paper's four-dimensional coordinates. It is a weighted sum of the first facet's six vertices, with weights **(1, 108, 14, 6, 113, 1) / 243**.
- The sixth vertex of the last facet in the paper's unfolded matrix.

The shared unfolded reading is **(−20, 64, 448)**, the last column of that matrix. The weighted first-facet calculation agrees with this column. The separate displayed triple in the text below the matrix does not.

| Counts in this check | Value |
| --- | ---: |
| Vertices in each endpoint octahedron | 6 |
| Source points selected for the recovery check | 2 |
| Distinct unfolded readings of those two sources | 1 |

For two points in the first facet, the first chart sends their difference to the difference of their images: **M₁(B − A) = M₁(B) − M₁(A)**. The two sources that meet use different facet charts. Their equal readings do not say that a single linear map sent their original difference to zero.

On this two-source slice, the facet tag distinguishes the recovered point. This is not a claim that the two points exhaust the full chain's fiber. The paper supplies the ridge chain; the Lean check verifies the endpoint arithmetic, the strict interior inequality, the displacement law for the first chart, and recovery on the two selected tags. It does not rebuild the other twelve placements.

~~~sh
lean --trust=0 verification/mathlib/Cell24Overlap.lean
~~~
