# A Khintchine type theorem for affine subspaces

## Original question

Let L be a positive-dimensional affine subspace of R^D. For every positive nonincreasing function ψ on the positive integers with divergent sum of ψ(q)^D, is almost every point of L approximable by integer numerators at infinitely many positive denominators q, with every coordinate error |q x_i − p_i| < ψ(q)?

- [Daniel C. Alvey, original paper](https://arxiv.org/abs/2002.06221)
- [Catalog entry](https://lefttosolve.com/p/arxiv-2002.06221)
- [Pinned Lean statement](https://github.com/lefttosolve2/open-math-agents/blob/3211839da681b6e2eb741bb15065194e640d95f4/statements/arxiv-2002.06221.lean), blob 7a511e058d93d0c62ab79280e8c4af5cdba91ff3

The statement matches the divergence conjecture, not merely the theorem established under Alvey's multiplicative Diophantine hypothesis. The later [Huang paper, Theorem 2.1 and Section 2.1.1](https://arxiv.org/html/2208.04255v2) establishes Khintchine type under its ordinary exponent condition and explicitly separates the unrestricted divergence conjecture from convergence. Neither cited result alone resolves the unrestricted catalog target. The null exceptional set is measured in the dimension of L, whereas the series uses the ambient dimension D.

## Affine shape

Pin the exact coordinate representation of the original subspace and the integer numerator lattice. After selecting independent original coordinate axes, write a graph chart x=(u,Mu+b), where u has m coordinates, the remaining n coordinates have affine coefficients M and b, and D=m+n. Recover u from the first m readings. This chart is not a license to replace the ambient integer lattice by a real affine image.

For a positive denominator q and integer numerator vectors a and c in the two coordinate blocks, let e=qu−a. The remaining ambient residual is exactly

    q(Mu+b)−c = M e + (Ma+qb−c).

The right-hand terms are the transported continuous error and the residual of the original integer numerator addresses. Both must be compared at the same q and tolerance. Merely proving that u is close to a rational point does not admit the remaining coordinates.

## Current checkpoint

[AffineApproximationChart.lean](AffineApproximationChart.lean) checks thirteen declarations in Lean 4.33.1 at trust zero with standard axioms only and no warnings:

- Exact linear subtraction, scaling and ambient residual identity.
- Necessary and sufficient fixed-denominator hit test with the original two integer numerator vectors; both directions recover the witnesses.
- Exact parameter recovery and transfer from split coordinates to Fin (m+n) via coordinate relabeling.
- The metric row bound |(Me)_j| ≤ (sum_i |M_ji|) δ when every |e_i| ≤ δ, and sufficient split error budget requiring the transported error and integer row residual to fit the very same tolerance.
- Integer translations preserve the entire original set of successful positive denominators without changing ψ. For an arbitrary real shift this is not automatic: 0 passes q=1 at tolerance 1/4; 1/2 fails. This finite obstruction is not a refutation of divergence.

Source SHA-256 c0274628cd19f22848f8cc212d1979a205842f4d8b290b41bda4ea7481f6b094; log b933f28634938aabc259a162e12a6a5ac74d4ef2d0e8428565a61fe21f716036. The check covers the exact algebraic and metric gate for a graph chart; no measure-theoretic full-measure assertion has been proved.

## Next checkpoint

Clear rational denominators of M and b by a common positive integer D₀. Recover the original integer numerators at denominators D₀q, using exact scaled parameter errors and row bounds. Then compare the rescaled approximation function and divergence sum without changing the ambient exponent. The classical metric theorem, monotonicity, and measure transport are separate conditions.
