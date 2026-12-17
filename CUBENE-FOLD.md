# Cubene: projection of a carbon cage

[Cubene is 1,2-dehydrocubane](https://doi.org/10.1021/ja00229a057). This example uses the eight vertices and twelve edges of its carbon skeleton, with the model edge 1–2 marked as the alkene edge. The `(x,y,z)` values are exact integer labels for the graph, not measured carbon positions. [Ding et al.](https://doi.org/10.1038/s41557-025-02055-9) report experimental trapping and discuss the unusual bonding using calculations. Neither result follows from this graph.

| Carbon vertices | Carbon edges | On the middle plane | Distinct planar readings |
| ---: | ---: | ---: | ---: |
| 8 | 12 | 0 | 4 |

The projection keeps `(x,y)`; reflection changes the sign of `z` and preserves the listed edges. Each of the four readings has two sources. The marked edge has endpoints `A = (0,0,-1)` and `B = (0,0,1)`. Both read `(0,0)` even though `B − A = (0,0,2)`. One side bit in the model distinguishes the endpoints. The reading and signed height recover the exact labeled point.

A common translation of the endpoints leaves their directed difference unchanged. Projection preserves the first two components of that difference, not the third. The translated points need not remain inside the original finite model.

The [standalone Lean proof](verification/mathlib/StrainedCageFolds.lean) checks the counts, edge reflection, complete projection fibers, marked-edge collision, and recovery. It also covers the [1,7-quadricyclene model](QUADRICYCLENE-FOLD.md). It does not calculate bond order, bond angle, strain, or stability.

~~~sh
lean --trust=0 verification/mathlib/StrainedCageFolds.lean
~~~
