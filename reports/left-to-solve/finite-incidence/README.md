# Finite incidence: one construction, three questions

A cell is a point (x,y). Keep its row and column as two readings. Each Latin square adds one more reading. Any pair of distinct readings must recover the cell: a row and a square encodes row injectivity, a column and a square encodes column injectivity, and two squares encode orthogonality. In the prime-power construction, the readings come from distinct directions in a finite affine plane. For arbitrary orders, the recovery condition remains meaningful, but a finite-field model is not assumed.

| Original question | Exact Lean target | What is still missing |
| --- | --- | --- |
| Must a finite projective plane have prime-power order? | [Projective-plane conjecture](https://lefttosolve.com/p/Erdos723.erdos_723) | All orders, not just a finite check. The bounded branch through 11 is a known result awaiting full formalization. |
| Do three mutually orthogonal Latin squares exist at order 10? | [Existence of three squares with pairwise injective readings](https://lefttosolve.com/p/aist-three-mols-order-10) | The third square. The current graph reduction has a proved implication and a remaining graph-witness branch. |
| Can you always guarantee at least a constant times the square root of the order? | [Square-root conjecture](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/724.lean#L64-L72) | A uniform bound on non-prime-power orders. No fixed-order result establishes the asymptotic statement. |

## Keep these underneath their own question

**Full projective planes.** [Prime-power existence](https://lefttosolve.com/p/Erdos723.erdos_723.variants.prime_power_is_projplane_order) is the proved converse, not a proof that only prime powers work. The [Bruck–Ryser restriction](https://lefttosolve.com/p/Erdos723.erdos_723.variants.bruck_ryser) rules out some orders, not all non-prime-powers. [Through order 11](../erdos-723/README.md), the order-6 exclusion and arithmetic are already checked; the parked order-10 formalization still has weight-16 and primitive-weight-19 obligations. [Order 12](https://lefttosolve.com/p/Erdos723.erdos_723.variants.eq_12) is a separate open case.

**Three squares at order 10.** The pinned source has [an explicit pair](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/724.lean#L73-L142). The published projective-plane exclusion prevents a full family of nine. Neither certifies or rules out a triple. A failure to extend one pair is not a failure to extend every pair.

**Square-root guarantee.** The checked finite-field step supplies the [prime-power bound](https://lefttosolve.com/p/Erdos724.erdos_724.variants.wilson.R1.H1). The [order split](../erdos-724/README.md) shows why only the other orders need new work. The Bose–Parker–Shrikhande lower bound of two and the Chowla–Erdős–Straus, Wilson, and Beth exponents are known results with checks in the catalogue snapshot. They are not new proof targets for this pass, and none reaches exponent one-half.

## Shared Lean result

[PairReadings.lean](PairReadings.lean) proves both directions of the row-column representation for any set of square readings. For three squares of order 10, it turns the problem into five readings, including the row and column, with the same pairwise recovery condition. It changes the representation without changing the existence question. It does not produce a triple, prove the projective-plane correspondence, or close the square-root bound.

Nothing here was submitted to Left to Solve.
