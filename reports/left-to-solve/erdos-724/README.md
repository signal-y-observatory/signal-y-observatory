# Erdős 724: How many orthogonal Latin squares are guaranteed?

[Left to Solve overview](../README.md) ? [Problem map](../PROBLEMS.md)

**Problem.** Let f(n) be the maximum size of a mutually orthogonal family of Latin squares of order n. Is there one constant c > 0 such that f(n) ≥ c√n for every sufficiently large n? [Exact Lean target](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/724.lean#L64-L72).

A Latin square uses each symbol once per row and column. Orthogonality means that the two symbols read from a cell, one from each square, determine the cell uniquely.

## Proof map

| Lane | What it supplies |
| --- | --- |
| Prime-power orders | The [accepted finite-field step](https://lefttosolve.com/p/Erdos724.erdos_724.variants.wilson.R1.H1) gives f(pᵏ) ≥ pᵏ − 1. This already exceeds square-root scale for large orders. |
| All sufficiently large orders | The catalog checks [Wilson's exponent 1/17](https://lefttosolve.com/p/Erdos724.erdos_724.variants.wilson). This is a known lower bound, not the 1/2 target. |
| Orders that are not prime powers | A single uniform square-root lower bound on these orders is enough. No such bound has been established here. |

## Checked checkpoint

[Lean](Erdos724Intake.lean) proves both directions of the reduction to orders that are not prime powers, using the prime-power bound as an explicit input. In the return direction, take the smaller of the constant for the remaining orders and 1, and ignore orders below 3. The proof holds for any counting function f; the application here takes f to be the pinned upstream maxMOLS. The standalone check does not import the upstream conjecture.

**Next:** Check exactly what the [accepted product bound](https://lefttosolve.com/p/Erdos724.erdos_724.variants.wilson.R1.H2) can supply on the remaining orders. Orders of the form 2p, for odd prime p, are a test of the gap between that construction and a uniform square-root bound.

Nothing submitted to Left to Solve.
