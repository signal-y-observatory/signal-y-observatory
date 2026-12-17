# Gaudiene C₇₂: cage graph and projection

[Sundholm's 2013 paper](https://pubs.rsc.org/en/content/articlelanding/2013/cp/c3cp51042e) proposes a calculated C₇₂ cage. [A later graph construction](https://pubs.rsc.org/en/content/articlelanding/2015/nr/c5nr04370k) describes subdividing two thirds of the edges of a truncated octahedron. This example models the resulting connectivity. Its coordinates are ideal, not measured bond lengths, and the proof does not address synthesis or stability.

The parent vertices are the signed permutations of (0, 1, 2). Adjacent vertices have squared distance 2. Exactly 24 edges lie between a square and a hexagon: subdivide each into three bonds, in the order single–triple–single. Leave the 12 hexagon–hexagon edges in place as double bonds. In this coordinate model the two inserted sites are one and two thirds of the way along the parent edge.

| Quantity | Count |
| --- | ---: |
| Original vertices; added sites | 24; 48 |
| Sites in the resulting cage | 72 |
| Single, double, triple bonds | 48, 12, 24 |
| Bond edges, counting each triple or double as one edge | 84 |
| Square-derived and hexagon-derived faces | 6 and 8, each with a 12-bond boundary |

## Projection and recovery

Keep (x, y) and drop z. Of the 72 sites, eight have z = 0; the other 64 form 32 reflection pairs. The projection has 40 different readings. The bit recording whether z < 0 distinguishes every pair and recovers all 72 sources from the verified list.

The Lean file stores coordinates multiplied by three. For example, two inserted sites are A = (6, 2, 1) and B = (6, 2, −1), with displacement B − A = (0, 0, −2). Both readings are (6, 2); the projected displacement is zero. The sign bit distinguishes these sites. It is not a claim about source recovery without that witness.

A common translation preserves the source displacement B − A. The linear projection transports that displacement to P(B) − P(A); it need not preserve the full vector. This is an example of edge subdivision and a subsequent projection, not a claim that the chemical geometry is obtained by an affine map from C₆₀.

## Lean

The [standalone proof](verification/mathlib/GaudieneProjection.lean) checks the cage and face counts, linear displacement transport, the collision, and recovery of every modeled site.

~~~sh
lean --trust=0 verification/mathlib/GaudieneProjection.lean
~~~
