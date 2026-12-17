# E₈ reflection fold

The standard E₈ root set has 240 points in eight dimensions: 112 vectors ±eᵢ ± eⱼ with i ≠ j, and 128 vectors (±1/2, …, ±1/2) with an even number of minus signs. See the [standard coordinates in the MIT Lie groups notes](https://ocw.mit.edu/courses/18-755-lie-groups-and-lie-algebras-ii-spring-2024/mit18_755_s24_lec_full.pdf#page=125).

## The fold

Reflect across the hyperplane x₁ = x₂. The reflection swaps the first two coordinates and leaves the other six alone. For each reflection pair, the fold keeps the root whose first two coordinates are in increasing order. Roots on the hyperplane are unchanged.

| Quantity | Count |
| --- | ---: |
| Original roots | 240 |
| Roots on the hyperplane | 126 |
| Pairs off the hyperplane | 57 |
| Distinct folded representatives | 183 |

Of the integer roots, 60 have both nonzero coordinates outside positions 1 and 2, and two have the same sign in positions 1 and 2. Of the half-integer roots, 64 have equal first two coordinates. Thus 126 stay fixed and the other 114 form pairs.

## Displacement and recovery

Separate the fold from the linear projection. The fold chooses a representative. The projection retains the sum of the first two coordinates and the last six coordinates. The sum is twice the orthogonal projection's common first coordinate. Reflected roots give the same reading.

For endpoints A and B, the projected difference is P(B − A) = P(B) − P(A). A common ambient shift preserves B − A. It need not keep either shifted point in the root set.

For example, A = e₁ − e₂ and B = e₂ − e₁ are different roots, with B − A = −2(e₁ − e₂). Both project to zero. The reading cannot identify the original root. Retaining x₁ − x₂ alongside x₁ + x₂ recovers both coordinates. If the record retains the folded representative instead, one side bit tells whether to undo the swap.

The two examples use different operations. The [Buckyball construction](BUCKYBALL.md) cuts an icosahedron's edges to make new vertices. This example identifies existing E₈ roots in reflection pairs. It is a fold of the finite root set, not of the whole lattice or a count of graph-ball neighborhoods.

## Lean

The [standalone proof](verification/mathlib/E8RootFold.lean) uses doubled integer coordinates. It checks the two root counts, distinctness, reflection closure, the folded and projected counts, and recovery with the retained side information. It also proves displacement projection and common translation cancellation (for equal-length coordinate lists).

~~~sh
lean --trust=0 verification/mathlib/E8RootFold.lean
~~~

Checked with Lean 4.36.0. The reported axioms are standard Lean axioms; neither native evaluation nor a placeholder is used. The existing [E₈ basis construction](SignalY/E8Construction.lean) is a separate proof.
