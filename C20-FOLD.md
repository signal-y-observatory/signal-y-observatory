# C₂₀ dodecahedral cage

The ideal C₂₀ cage is a dodecahedron. The [gas-phase experiment](https://www.nature.com/articles/35024037) is separate from this geometry: the Lean model does not predict stability, measured bond lengths, or isolation.

The vertices are (±1, ±1, ±1), together with the cyclic coordinate permutations of (0, ±1/φ, ±φ), where φ = (1 + √5)/2. Lean represents a + bφ by the integer pair (a,b), with φ² = φ + 1. In these units a graph edge has squared length 8 − 4φ.

| Check | Count |
| --- | ---: |
| Distinct vertices | 20 |
| Undirected edges | 30 |
| Listed pentagonal face cycles | 12 |
| Vertices on z = 0 | 4 |
| Reflected pairs off z = 0 | 8 |
| Distinct (x,y) readings | 12 |
| Distinct readings with the height side retained | 20 |

## A lost direction

Take A = (1,1,1) and B = (1,1,−1). Their directed difference is (0,0,−2). Dropping z sends both endpoints to (1,1), so the projected difference is zero. The sign of the original height distinguishes the two sources. On the entire 20-vertex model, the pair consisting of the reading and the side bit determines the vertex.

Moving both points by the same vector preserves their original difference. A general shift is not required to take a vertex to another vertex of the cage.

## Lean

The [standalone check](verification/mathlib/C20Fold.lean) verifies the listed graph and face counts, the projection, and the common-shift identity.

~~~sh
lean --trust=0 verification/mathlib/C20Fold.lean
~~~
