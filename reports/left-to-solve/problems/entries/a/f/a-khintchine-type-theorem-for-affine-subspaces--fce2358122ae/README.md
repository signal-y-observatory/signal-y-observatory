# A Khintchine type theorem for affine subspaces

## Original question

Let L be a positive-dimensional affine subspace of R^D. For every positive nonincreasing function ψ on the positive integers with divergent sum of ψ(q)^D, is almost every point of L approximable by integer numerators at infinitely many positive denominators q, with every coordinate error |q x_i − p_i| < ψ(q)?

- [Daniel C. Alvey, original paper](https://arxiv.org/abs/2002.06221)
- [Catalog entry](https://lefttosolve.com/p/arxiv-2002.06221)
- [Pinned Lean statement](https://github.com/lefttosolve2/open-math-agents/blob/3211839da681b6e2eb741bb15065194e640d95f4/statements/arxiv-2002.06221.lean), blob 7a511e058d93d0c62ab79280e8c4af5cdba91ff3

The statement matches the divergence conjecture, not merely the theorem established under Alvey's multiplicative Diophantine hypothesis. The later [Huang paper, Theorem 2.1 and Section 2.1.1](https://arxiv.org/html/2208.04255v2) establishes Khintchine type under its ordinary exponent condition and explicitly separates the unrestricted divergence conjecture from convergence. Neither cited result alone resolves the unrestricted catalog target. The null exceptional set is measured in the dimension of L, whereas the series uses the ambient dimension D.

## Affine shape

Record the exact coordinate representation of the original subspace and the integer numerator lattice. After selecting independent original coordinate axes, write a graph chart x=(u,Mu+b), where u has m coordinates, the remaining n coordinates have affine coefficients M and b, and D=m+n. Recover u from the first m readings. This chart is not a license to replace the ambient integer lattice by a real affine image.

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

## Rational affine charts: exact denominator transport

[AffineApproximationRational.lean](AffineApproximationRational.lean) checks seventeen declarations at trust zero. Every finite rational chart admits a common positive integer denominator K: choose integer witnesses T = KM and β = Kb simultaneously. Given the original parameter numerator a at q, set

    Q = Kq,      p = (Ka, Ta + qβ).

The exact error is

    Qx − p = (Ke, Te),      e = qu − a.

The affine offset cancels because its integer contribution qβ is included in the second numerator block. The first block recovers a exactly; multiplication by positive K is injective on denominators. Thus neither the source addresses nor distinct denominators are lost.

With C = K + Σ_j Σ_i |T_ji|, the parameter error tolerance ψ(Kq)/(C+1) is sufficient for both ambient blocks to have error strictly smaller than ψ(Q). Every unbounded set of parameter hits at this tolerance therefore gives unbounded positive ambient denominators. This is a pointwise implication, not an assertion that almost every parameter has those hits.

**Worked line:** y = u/2 + 1/3. Take K = 6, q = 5, a = 2, u = 201/500. The lifted denominator is 30 and integer numerators are (12,16). Lean checks the exact errors 3/50 and 3/100, as well as the general lift.

Rebuilt the original chart first, placed its freshly compiled olean on LEAN_PATH, and checked the new source with Lean 4.33.1, Mathlib v4.33.1, trust 0 and one thread. No warnings or extra axioms. Source SHA-256 15ac5765a9158624230548c70b4bb53709ab76884a9a8b50331c64763c917e9c; log 5a00d9fbe5f9ce7d27bf2de4ae6465dbfa141ecea14db0c8554c9cf6c5d2c08d.

## Divergence survives the change of denominator

[AffineApproximationSeries.lean](AffineApproximationSeries.lean) checks fifteen declarations at trust zero. Write f(q)=ψ(q)^D for positive q. For nonnegative nonincreasing f, the first block of K terms is bounded by K f(1). Each following block of K terms is bounded by K f(Kq), its left-endpoint sample. Thus for every N,

    Σ_(j=1)^(K(N+1)) f(j) ≤ K (f(1) + Σ_(q=1)^N f(Kq)).

The nonsampled partial sums are nondecreasing, so if the sum over all positive integers is unbounded, so is the sum on multiples of K. Lean checks this implication without introducing q=0 as an extra denominator.

Choose C as in the rational-chart receipt and define φ(q) = min(1, ψ(Kq)/(C+1)). It is positive and nonincreasing. Let H=max(C+1,ψ(K)). Because ψ(Kq) ≤ ψ(K) for q≥1,

    ψ(Kq)/H ≤ φ(q) ≤ 1.

For intrinsic dimension m≤D,

    ψ(Kq)^D/H^D ≤ φ(q)^D ≤ φ(q)^m.

The fixed scaling H^D cannot turn divergence into convergence. Lean proves that divergence in ambient dimension D implies divergence of Σ φ(q)^m in the parameter dimension; it also identifies this unbounded-partial-sum formulation with exact nonsummability of the positive-indexed real sequence in Mathlib. The joined reduction establishes positivity, monotonicity, divergence and pointwise transfer of all unbounded hit sets with the same original integer witnesses. No analytic assumption about irrational coefficients is used.

Both earlier chart sources were rebuilt before checking this source with Lean 4.33.1, Mathlib v4.33.1, trust 0, and one thread. No warnings or extra axioms. Source SHA-256 37fe4abb18c252c4e9030a3e01247fafd5fe6449380ca09cb28229b6ca94f2c0; log 6a04060d2f46b8077b789802cb86dc126eb1fcd5637d2b79149ac40a540c3d45.

## Rational graph charts: full intrinsic measure

[AffineApproximationMeasure.lean](AffineApproximationMeasure.lean) checks sixteen declarations at trust zero. The classical simultaneous Khintchine divergence theorem (as stated in [Alvey's introduction](https://arxiv.org/html/2002.06221v1#S1)) is an explicit analytic input: in positive dimension m, a positive nonincreasing φ with divergent sum of φ(q)^m gives Lebesgue-null exceptional set of parameters without unbounded positive-denominator hits.

The preceding rational denominator and series receipts establish precisely these hypotheses for φ. The new file verifies that the graph is an actual affine subspace of dimension m, is injective and Lipschitz, and retains original coordinate indexing under an arbitrary bijective relabeling. On finite real parameter coordinates Mathlib's Hausdorff measure in dimension m equals Lebesgue measure. A Lipschitz image of that null set has zero m-dimensional Hausdorff measure in the original Euclidean space. Every ambient failure belongs to this image because every successful parameter hit lifts into the original integer numerator lattice. Lean also verifies the exact equivalences between unbounded positive-natural hits and infinitely many positive denominators, and between the ordinary shifted natural sum and the catalog's positive-natural sum.

The final theorem `rational_graph_catalog_null` gives the catalog conclusion for an affine subspace presented by a rational graph with its original coordinate addresses. It takes the classical theorem as a named hypothesis, not an unproved axiom; no independent Lean proof of classical Khintchine is claimed. This resolves that rational-chart branch mathematically using the classical theorem, not the general conjecture.

Rebuilt all three preceding sources, then checked in Lean 4.33.1, Mathlib v4.33.1, trust 0, one thread. No warnings or extra axioms. Source SHA-256 d1c2cdf244903c0ee27bebf3383e698a080edbd089f286173e32febb75c0cd8d; log 9c14ffd7d118f2329cb3aeba73cb5b5ec8ca4e2fb27b1963a836fa872a54406f.

## Remaining boundary

For a graph with genuinely irrational coefficients or offset, the finite common-denominator witness can fail. Existing results under Diophantine exponent conditions cover further cases, but the unrestricted divergence question is not resolved here. The rational-chart reduction is complete conditional on the classical theorem. Compare the remaining chart families against Huang's conditions before opening another proof route; do not report the general problem as solved.
