# Proofs by affine shape

<a name="proof-area"></a>

Start with the mathematical operation, not the object it happens to act on. For an affine map $f(x)=Mx+t$, the transported displacement is $Mr$ when $B-A=r$. Only a common translation or a map fixing $r$ leaves the displacement unchanged. A projection can lose information; recovery requires its original witness.

[Midpoint audit](MIDPOINTS.md) is the entry point for the whole repository: original target, shared proved relationship, remaining gate. [Source audit register](MIDPOINT-SOURCES.tsv) retains every indexed Lean path without treating a classification as a proof.

The proof area has one route for each construction. Examples may appear in several routes; their original proof files and questions are not duplicated or renamed.

## Translation and change of coordinates

**Move:** translate, change basis, or transport both endpoints. **Fixed:** the directed difference for a common translation, or its prescribed image under the linear part.

- [Locked movement](../SignalY/AffineTranslationMovement.lean), [linear reconstruction](../SignalY/AffineLinearReconstruction.lean), [discrete balls](../BALL-GRAPH.md).
- [Plane sets similar to affine images](LEFT-TO-SOLVE.md): similarity requires more than affine equivalence.
- [Ramanujan: sum and difference coordinates](../RAMANUJAN.md#3-changing-coordinates-without-losing-the-pair).

## Affine combinations and new sites

**Move:** form a midpoint, affine hull, or an interpolated site; extend a carrier. **Fixed:** the exact parent endpoints, coefficients summing to one, and incidence where required.

- [C60 oriented-edge truncation](../BUCKYBALL.md), [Gaudiene edge subdivision](../GAUDIENE-PROJECTION.md), [other cage constructions](../CAGE-FAMILIES.md).
- [Finite affine configurations and point extensions](../reports/left-to-solve/finite-affine-configurations/README.md).
- [Hull and projection](../SignalY/AffineProjection.lean): closure in the stated word carrier.

## Projection, fibers and residues

**Move:** apply a potentially many-to-one reading, quotient or residue map. **Fixed:** the source relation and its exact membership and recovery witness; equal readings alone never establish equal sources.

- [Ternary recovery](../tools/proof-view/LAYER-EVIDENCE.md), [exact residue lift](../SignalY/ExactResidueLift.lean), [Leech coordinate reconstruction](../SignalY/LeechCoordinateRecovery.lean).
- [C20](../C20-FOLD.md), [E8 reflection](../E8-FOLD.md), [H4 shell separation](../H4-FOLD.md), [Cubene](../CUBENE-FOLD.md), [quadricyclene](../QUADRICYCLENE-FOLD.md).
- [Deterministic broadcast projection](../BROADCAST-PROJECTION.md): recover the receiver readings, not the unobserved input.
- [Ramanujan residue classes](../RAMANUJAN.md#2-selecting-a-repeating-class).
- [Gluing compatible affine maps](../reports/left-to-solve/problems/entries/n/0/necessary-and-sufficient-conditions-for-affine-m--01bc0c483e78/README.md): retain original domain labels, identify exact overlap witnesses, and factor through the coordinate-sum kernel precisely when the overlap span equals the lost relation space. Original necessary-and-sufficient condition checked. For finite domains, exact marked and overlap spanning columns yield rank(O)+rank(TP)=rank(P); connected overlap by itself fails on two convex intervals.

## Iterated and conditional transport

**Move:** compose legal steps, change charts or follow a residue-selected branch. **Fixed:** the original target and each intermediate address; compose the actual maps, not just their projected endpoints.

- [Path composition](../SignalY/AffinePathComposition.lean), [nested-gate replay](../SignalY/ProofViewNestedGate.lean), [24-cell chain recovery](../24-CELL-RECOVERY.md).
- [Collatz: residue-gated affine itinerary](../reports/affine/iterated-transport/collatz/README.md): the finite affine receipt and branch recovery are checked; the universal convergence conjecture remains open.
- [Ramanujan: cubic fold](../RAMANUJAN.md#5-repeating-a-geometric-fold), [recurrence](../RAMANUJAN.md#6-moving-through-a-recurrence), [successive terms](../RAMANUJAN.md#9-from-one-term-to-the-next).
- [Finite broadcast repair](../BROADCAST-FINITE-REPAIR.md), [round and resume](../BROADCAST-FINITE-ROUND.md): retained packet histories, not a global affine channel.

## Incidence, intersection and bounded configurations

- [Binary affine cover with exact omissions](../reports/left-to-solve/problems/entries/c/5/covering-all-but-k-points-with-affine-subspaces--5b0fb4f55882/README.md): maximal family of actual flats avoiding B determines attainability, feasible family sizes form an interval, and affine automorphisms preserve the exact omitted set and size gate. Catalog inclusion-exclusion count independently replayed. Rank-one binary flats are exactly pairs; p=2ⁿ−k is attainable iff p≠1, with minimum ⌈p/2⌉. Rank zero has a unique singleton cover for every k; higher-rank capacity and one-flat shape gates checked. All binary flats recovered exactly by cardinality and displacement closure; equal-size plane and affine basis differ in admission. Hyperplane covers have exact minimum codimension of the nonempty omitted flat (two when it is empty).
- [Half-partition affine flats](../reports/left-to-solve/problems/entries/d/7/disjoint-union-of-affine-subspaces-contains-a-la--73b4b9d4d24a/README.md): two disjoint binary cells merge into a flat of one higher dimension exactly when their direction subspaces agree; the general superlogarithmic guarantee is refuted by the independently replayed original proof.

**Move:** join, intersect, extend or traverse a specified incidence structure. **Fixed:** original points, lines, edges or cell addresses; an affine carrier may supply the geometry, but graph incidence is a separate witness.

- [Finite incidence](../reports/left-to-solve/finite-incidence/README.md), [Erdős 723](../reports/left-to-solve/erdos-723/README.md), [Erdős 724](../reports/left-to-solve/erdos-724/README.md).
- [Erdős 1159](../reports/left-to-solve/problems/entries/e/7/erdos-problem-1159--71bf505a89cc/README.md): the original incidence moments rule out cap three at order ≥5 and bound the mass at cap four; the affine chart preserves exact line coverage, and characteristic-two graph fibers give a precise translate-coverage test and field-size ceiling for vertical translates; three different coefficients give cap six in the characteristic-two projective field chart; unrestricted triples give cap six at F₁₃ but fail at F₁₉; a structural odd-field bound excludes any fixed pure-quadratic family.
- [Line pencils, polygon covers, tangent sides and forbidden configurations](LEFT-TO-SOLVE.md).
- [Cage adjacency and generation](../CAGE-FAMILIES.md): graph enumeration, incidence changes and physical realization have different gates.

## Additive relations and spectral counts

**Move:** take sums, equal differences, translated pieces or quotient-frequency readings. **Fixed:** the original tuple positions, exact collision multiplicities, and the same pool on both sides of a bound.

- [Cap-set spectrum proof map](CAP-SET.md): the conditional Fourier contradiction is checked at slope 20/n; the joined source proof is checked at slope 1/n.
- [Finite affine configurations](../reports/left-to-solve/finite-affine-configurations/README.md): distinguish forbidden-pattern counts, midpoint triangles and extension counts.
- [Green 50: dense affine fibers in binary sumsets](../reports/left-to-solve/problems/entries/b/1/ben-green-s-open-problem-50--14ea37abe77b/README.md): recover the full direction of a dense fiber, preserve quotient codimension, recover complete period fibers, lift dense local slices with an exact codimension budget, and identify when no such slice can exist.

## Additional structure: metric, algebraic and analytic conditions

- [Affine group actions on compact convex bodies](../reports/left-to-solve/problems/entries/a/9/affine-endomaps-and-isometries-of-convex-bodies--96b6496f337e/README.md): equicontinuity is necessary and sufficient for a continuous injective affine Hilbert-space realization with invariant distances. Paired forward/inverse maps give a compact group closure; original points, affine combinations and action are recovered exactly, then Haar reindexing preserves distances. A relative interior ball and carrier diameter yield a shared modulus in finite dimensions, without assuming individual continuity. The compact Hilbert cube and normalized coordinate transpositions exhibit arbitrarily close points mapped unit distance apart, excluding any continuous injective isometric realization.
- [Affine almost-symmetry shells](../reports/left-to-solve/problems/entries/a/a/an-affine-invariant-of-convex-bodies--a3cda68bbb80/README.md): both original inclusions, inverse movement, composition budget and conjugate recovery are exact. Matrix admission forces invertibility; symmetric-core reduction and integral monotonicity checked. The complete existing planar disk comparison independently replayed; exact definitions joined. Closed at original planar Question 3 scope.
- [Reflected convex hulls and ellipsoids](../reports/left-to-solve/problems/entries/a/d/an-affine-characterization-of-ellipsoids--dd2c9cf9f18d/README.md): exact affine transport of reflection, hull, frontier and volume. Existing nonellipsoidal symmetric area-one hexagon has constant f=7/3 at every boundary point; replay and additional minimum comparison refute Questions 1, 1b and 2, while central symmetry implication 1a is separate. Opposite supports split into fixed half-width plus variable imbalance; common directional balance iff symmetry. Equal scalar hull volume need not preserve support. Exact triangle edge map: hull is a recovered parallelogram for every anchor, area-one affine triangle boundary f=2+2|2t−1| (4 at both vertices, 2 at midpoint). Finite edge events preserve all orientation and coordinate signs, supporting pairs and labeled collisions; fixed-order shoelace sums are affine. Exact maximal supporting faces and a complete cyclic certificate transport between events, including collinearity and coincident labels. Given a complete frontier cover and singleton face overlaps, exact radial triangle partition and Lebesgue shoelace area now checked; Exact finite halfplane frontier coverage and singleton overlap conditions now checked; Strict separation, finite first contact and extremal line recovery prove exact original-hull membership under all maximal supporting halfplanes; Complete distinct face list gives actual area. Finite event and two interior readings per gap give exact constancy test with automatic duplicate-free maximal-pair selection. Centered original/reflected hull alignment and Euclidean area transport give the exact finite whole-boundary test for full-dimensional polygons in an interior-origin chart. Exact rational 6×5 grid replay (not individual Lean kernel checks): 102,151 hulls, 6,275 affine classes; all 6,202 noncentral classes excluded, seven only at midpoints. General Question 1a remains unresolved. Fixed transverse fibers and Fubini now prove convexity of actual reflected-hull area along a horizontal anchor line for any compact convex planar body; endpoint and midpoint equality suffice within each affine edge chart. Area equality now equivalent to simultaneous upper and lower lifted extremizers on every nonempty transverse fiber (full-dimensional intermediate shadow); exact sectionwise mixture recovery removes the almost-everywhere exception.

- [Simultaneous approximation on affine subspaces](../reports/left-to-solve/problems/entries/a/f/a-khintchine-type-theorem-for-affine-subspaces--fce2358122ae/README.md): exact graph-chart residual and numerator recovery; row norm pays for metric distortion, integer translations retain denominator sets. Rational charts admit a common denominator K; exact lifted errors (Ke,Te) and distinct positive denominators are preserved. Monotone sampling, capped scaling and intrinsic-exponent divergence are checked with exact nonsummability. Intrinsic dimension and Lipschitz null-set transport checked, yielding the rational graph branch conditional on classical Khintchine. Rational tilt and arbitrary offset transfer from the coordinate-subspace theorem, preserving the ambient exponent and affine offset error. Known exponent conditions audited; unrestricted divergence parked.

These are not automatically affine invariants. State the extra structure before reusing an affine result.

- [Minimum-area lattice parallelogram](../reports/left-to-solve/problems/entries/l/7/lattice-parallelogram-of-minimal-area-containing--77300c49aaf0/README.md): universal ratio 4, optimal ratio 2 for triangles and sufficient ratio 2 for cyclic convex quadrilaterals checked; exact finite integer candidate bound and membership verified. 2,031 larger hull witnesses tested computationally; unrestricted primitive charts, optimal integer strip widths and exact chord-area residue cost and determinant-one complement reduction checked. A new hexagon formally excludes the original-extreme-chord restriction while admitting a factor-two lattice enclosure. The fixed-height free-shear interval gate is exact; unrestricted endpoint feasibility is equivalent to the original area-budget question. Parked at open general sharpness.
- [Centrally symmetric lattice polytope](../reports/left-to-solve/problems/entries/p/4/points-of-a-centrally-symmetric-lattice-polytope--4685db3401a3/README.md): independent replay of the four-dimensional cube-containment counterexample; exact common-parity lattice and 24-cell shell correspondence checked.
- [Counting lattice polytopes by volume](../reports/left-to-solve/problems/entries/c/3/counting-lattice-polytopes-by-volume--30bb25bf90cd/README.md): exact integer-affine inverse chart, saturation, normalized volume and orbit gate checked. Simplex determinant mass and barycentric ratios survive the same change of chart. Full catalog fixed-normalized-cap asymptotic independently replayed at trust zero; fixed-dimension growth separate. A lattice triangulation recovers normalized volume as the sum of positive determinant masses, with null shared boundaries; equality of simplex count and mass iff all cells unimodular. Diagonal simplex orbits recover at least floor(d!B) classes at ordinary cap B. Bounded barycentric profiles give a checked explicit uniform upper K(v)(d+2)^(v−1), using v=ceil(d!B)+1 for ordinary caps; sharp joint growth remains separate.
- [Lattice subpolytope enumeration](../reports/left-to-solve/problems/entries/n/a/number-of-lattice-polytopes-contained-in-a-given--ae728973d917/README.md): catalog hull bijection and one-point parent replayed; exact deletion depth, unique parent, affine closure transport and elementary count bounds checked. Computational 3×3-grid replay visits 168 distinct outputs. The actual extreme-vertex lower bound is 2^max(0,v−d−1), since the optional choices survive exact relative convex closure. Fixed-order reverse search charges at most m(m+1) admission tests per output, with exact LP and rank gates; output-polynomial on an explicitly listed carrier.
- [Lattice paths in polytopes](../reports/left-to-solve/problems/entries/l/e/lattice-paths-in-polytopes--eaf13208f384/README.md): the original rational cutoff proof is independently replayed; bounded guarded balls recover full graph connectivity at radius m−1 on m actual feasible sites. Every permitted coordinate jump has an exact unit-step refinement of length equal to its coordinate displacement; connectivity is unchanged. With its step alphabet carried through a matching affine lattice chart, exact site recovery and all ball budgets are unchanged.
- [Voronoi conjecture](../reports/left-to-solve/problems/entries/v/6/voronoi-s-conjecture-on-parallelohedra--6000492cc061/README.md): the lattice and general tiling encodings preserve the same tile under the Venkov–McMullen retiling bridge; the metric pullback and exact lattice membership are reversible; unit products on closed facet-normal walks characterize positive reciprocal scalings; these define one symmetric form when the original displacements span. A checked positive facet-moment witness makes that form positive definite; oriented crossing paths recover the entire metric cell, including boundaries. Obtaining the compatible scales and geometric certificates remains separate. The high-dimensional affine-Voronoi target remains open.

- [Erdős 506: circle-to-line inversion](../reports/left-to-solve/problems/entries/e/3/erdos-problem-506--3d1c620b110a/README.md): a centered metric inversion preserves exact selected-point membership and exposes affine line incidence; the least-value comparison joins the two external endpoints without sampling.
- [Hurwitz radial inversion](../RADIAL-INVERSION.md): a fixed-shell scale; inversion across shells is nonlinear.
- [Triangle and norm-ball metric conditions](LEFT-TO-SOLVE.md); [Niemeier Gram and inverse receipts](../SignalY/NiemeierIdentity.lean) in the specified carrier.
- [Ramanujan formula studies](../RAMANUJAN.md): integer/algebraic correspondences do not alone prove infinite-series or analytic identities.
- [Broadcast erasure and feedback comparisons](../EXAMPLES.md#broadcast-channels): probability and capacity need their own hypotheses.
- [Exact commutator](../SignalY/ExactGroupCommutator.lean), [Setspace fibers](../SignalY/SetspaceFibers.lean), [atomic configuration model](../SignalY/AtomicConfiguration.lean): keep model-specific definitions and evidence; no general physical conclusion follows from a source listing.

## Scope and provenance

[The Lean file index](FILES.md) includes all 793 tracked sources, including the Collatz receipt and the forty-nine source-spectrum, recovered-scale, dense-block and rank-budget additions. The file index is the exact source inventory, not a total of solved problems or a claim that each declaration is affine. The [verification record](../VERIFICATION.md) records published and historical checks; the [manuscript evidence index](../publications/READING-EDITION-EVIDENCE.md) maps proof receipts to the original sections.

[Left to Solve by shape](LEFT-TO-SOLVE.md) covers reviewed proof tracks, including the [Goldbach finite submission](../reports/left-to-solve/grand-challenges/submission-ready/README.md). The [49,602-entry catalog](../reports/left-to-solve/problems/README.md) is fully indexed, but original-statement affine classification is still in progress. An unresolved, non-affine or mixed-structure question belongs in the register with its own conditions, not in a forced affine class.

[Example routes](../EXAMPLES.md) · [Problem map](../reports/left-to-solve/PROBLEMS.md) · [Repository overview](../README.md)
