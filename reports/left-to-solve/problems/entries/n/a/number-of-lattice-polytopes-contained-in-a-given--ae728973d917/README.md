# Number of lattice polytopes contained in a given lattice polytope?

## Original question

Given a convex lattice polytope, list or count its contained lattice polytopes of the same dimension. The author wants an enumeration that avoids visiting every subset and then removing duplicate hulls, and asks for bounds on the number of contained polytopes.

- [Original question](https://mathoverflow.net/questions/162178/number-of-lattice-polytopes-contained-in-a-given-lattice-polytope)
- [Catalog statement and evidence](https://lefttosolve.com/p/mo-162178)
- [Pinned Lean statement](https://github.com/lefttosolve2/open-math-agents/blob/3211839da681b6e2eb741bb15065194e640d95f4/statements/mo-162178.lean)
- [Pinned Lean proof by joce](https://github.com/lefttosolve2/open-math-agents/blob/3211839da681b6e2eb741bb15065194e640d95f4/proofs/mo-162178.lean)

## Affine shape

Keep the finite carrier $S=P\cap\mathbb{Z}^d$ fixed. A subpolytope is recovered by its complete lattice-point set $B=S\cap\operatorname{conv}(B)$, with the same affine span as $S$. This exact closure distinguishes different hulls and preserves the original lattice addresses. Deleting a point moves to a smaller admitted set only when closure and span remain intact. A common affine bijection transports the hull and carrier closure; it does not in general preserve the ambient integer lattice unless it also carries the lattice.

## Current checkpoint

The catalog proof was independently replayed at Lean 4.33.1 trust level zero. Its proof body was unchanged; narrower imports and the identical original proposition replaced the imported unproved declaration. Only standard axioms were used. It establishes a bijection between full-span closed subsets and contained lattice polytopes, and existence of a parent inserting one point at each step. The replay does not supply an executable parent, runtime theorem or sharp count bound.

[SubpolytopeEnumeration.lean](SubpolytopeEnumeration.lean) checks 11 declarations at trust zero, with only standard axioms:

- Affine hull and relative closure recover membership in both directions.
- For an admission predicate and a parent as in the catalog, generate children only by one deletion followed by admission and the exact parent test. Each node has a unique parent; the number of candidate children is at most the number of sites in that node.
- Every admitted set occurs at depth `S.card - B.card`; different depths cannot contain the same node. The enumeration recovers all admitted sets under the stated root, subset and parent hypotheses.
- There are at most `2 ^ S.card` admitted sets. If a fixed base is disjoint from optional sites and every optional selection remains admitted, there are at least `2 ^ optional.card` distinct admitted sets. This lower bound is conditional on those actual admissions.

[Finite grid replay](finite_grid_replay.py) chooses the first admissible insertion in a fixed address order. For the nine sites of the 3×3 grid it recovers 168 full-dimensional convex-closed sets, 167 tree edges, and examines 800 possible deletions; it agrees with an independent traversal of all 512 bit masks using the same exact integer hull-membership predicate. Depth counts: 1, 4, 14, 28, 41, 48, 32. Computational evidence, not a Lean proof of the numerical count.

The parent search needs exact closure and affine-span tests. A fixed site order avoids reliance on a distance metric for selecting the parent. The tree visits each distinct polytope once; this does not assert a bit-complexity result for generating all lattice sites, deciding hull membership, or counting without enumeration.

Replay evidence: statement blob `ed378a66fdd4cd601a3c00ce3bc96da3ab84659a`; proof blob `9addbc16ee41f99ec590708483fc38b6dcf56242`. Replay source SHA-256 `353a789b0fb541eb4d29293f61d38e86ac662e9db0c84ef364e4f8e908fd0c2f`; output `af941ee69dd7233461eab6de70b06fc5648471f014dc4ce4b1eb6f65ae9a5d5c`. New source SHA-256 `7291be4be270cd070d0a926541b7c44fc7a3da38ca312ac13151d15262b8a221`. No external submission.

## Count bounds from the actual vertices

[SubpolytopeExposedCount.lean](SubpolytopeExposedCount.lean) adds 19 checks at Lean 4.33.1 trust level zero. Let $m$ be the number of lattice sites in the containing polytope, $v$ its actual number of extreme vertices, and $d$ its full dimension. The checked count bounds (including the containing polytope) are

$$2^{\max(0,v-d-1)}\leq N\leq 2^m.$$

Select an affinely spanning anchor A from the original carrier with at most d+1 sites. Choose any subset C of optional extreme vertices outside A. Recover the complete lattice-point set by taking the original carrier's intersection with the convex hull of A∪C. Closure may add interior lattice points, but cannot add an unselected extreme vertex: it lies outside the hull of all other original sites. The checked recovery is exact: intersect the closed set with the optional vertex set to recover C. Inclusion of the closed sets is equivalent to inclusion of the selections. Thus each selection corresponds to a different full-dimensional contained hull, not just a different generator list.

The lower bound uses all actual extreme vertices (proved to be original lattice sites), not an assumption that every subset union was already closed. The exact stronger bound with a fixed spanning anchor is 2 raised to the number of vertices outside that anchor. Strict linear exposure suffices for optional-vertex admission, but the actual-vertex theorem does not require a supplied exposing functional.

Source SHA-256 `6f495513dfd6aef23d4557037db952a32ba7dfc45035943c9082622ad00fee59`; check log SHA-256 `c8e1076d0b7cc7faabd81c178811fbd944a2251a644ef48af133d8e3895a6fec`. All 19 declarations use only standard axioms. These are lower and upper bounds, not an exact closed formula for N.

## Enumeration work, with the geometric tests charged

[SubpolytopeSearchBudget.lean](SubpolytopeSearchBudget.lean) adds 20 checks at Lean 4.33.1 trust level zero. The parent selects the least available original address whose insertion is admitted, in a fixed total order. The replayed catalog existence theorem ensures that this parent exists for every proper admitted set. Children are exactly the one-point deletions that pass admission and return to their proposed parent; different deletion addresses cannot give the same child.

For an output B of cardinality b inside a carrier of m sites, a complete scan charges b candidate deletions, one admission test per deletion, and m−b+1 possible insertion tests per deletion. The checked charge is b(m−b+2), at most m(m+1). Early rejection and stopping at the first admissible insertion only reduce the charge.

For N distinct outputs the full traversal therefore charges at most N m(m+1) admission tests (plus one optional input/root gate). Charging at most m hull-membership queries and one exact affine-span test per admission gives at most N m²(m+1) hull queries and N m(m+1) span tests, before the optional root gate. The earlier exact-depth and unique-parent checks justify scanning the output family once, rather than generating all subsets and removing duplicate hulls.

Each hull query is exactly a finite linear feasibility system with one nonnegative variable per retained original site, sum of the variables one, and one coordinate equality per dimension. A nonempty candidate supplies a common anchor: the rank of its original displacement columns equals the carrier's displacement rank exactly when their affine spans agree. An empty candidate is handled separately. For explicitly listed integer coordinates, these are rational linear-program feasibility and rational matrix-rank tests. Standard polynomial-time rational linear programming (for example [Aspvall and Stone's analysis](https://www.sciencedirect.com/science/article/pii/0196677480900024)) and exact rank computation therefore give output-polynomial time on the listed carrier. This is an algorithmic consequence of the checked query bounds and standard external algorithms, not a Lean bit-complexity proof of an implemented LP solver. Obtaining the entire lattice-point list from a compact polytope description is a separate preprocessing cost.

The grid replay now counts 1,458 admission tests before exhaustive validation, below the charged complete-scan budget of 4,688 (168 outputs). This is computational evidence using exact integer planar predicates, not a general benchmark.

Source SHA-256 `145cd640ed0faa4fb90b0f92c24c0df3b60faa0a9d8107c00502d6f10974ecaa`; check log SHA-256 `cbaa9e146cccd73787b1e35336c941320559daa17e15c8ce5cca0a6b0169e3f3`. All 20 declarations use only standard axioms.

## Scope

The original duplicate-free list request and quantitative count-bound request have been addressed for the complete finite lattice-point carrier. The exact count can be obtained by counting tree outputs, but a faster counting-only algorithm and optimal count bounds are not claimed. No external submission.

## Next checkpoint

Move to the distinct question of [counting lattice polytopes by volume](https://mathoverflow.net/questions/394854/counting-lattice-polytopes-by-volume), where the object counted is an affine-unimodular equivalence class rather than a sub-hull of one fixed carrier.
