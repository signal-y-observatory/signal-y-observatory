# Problem map by affine structure

[Individual problem READMEs](problems/README.md) give every frozen entry its own editable checkpoint. The unit of work is the original mathematical question. Keep a variant underneath its question. When two entries ask the same thing, work on that question once. When two questions use the same affine structure but ask for different results, share the construction and keep both goals.

[Repository-wide affine proof map](../../proofs/README.md) groups shared operations across all projects; the original problem and its remaining obligation stay here.

## Convex combinations and metric conditions

The hull and midpoint constructions use affine combinations. Angle, norm, and volume need additional Euclidean or metric information. These are separate original questions.

- [Triangle in the unit disk](problems/entries/a/6/a-question-on-triangles-in-the-disk--6fdb89b6e044/README.md) (MathOverflow). Lean proves the angle bound for every point in the triangle except the anchor, where its denominator is zero.
- [Intersection of two ℓ¹ balls](problems/entries/l/f/lower-bound-on-the-intersection-of-l1-n-balls--f6d6121b0608/README.md) (MathOverflow). Lean checks a volume lower bound using a cube centered at the midpoint. The bound is not claimed to be sharp.
- [Erdős 506](problems/entries/e/3/erdos-problem-506--3d1c620b110a/README.md): metric inversion at a selected point yields a reversible affine line incidence; external classification and catalog sampling expression agree by least-value uniqueness on the same attainable-count set. Closed at original mathematical scope; full external proof not replayed locally.

## Line and facet incidence

- [Minimal polygon covers of a square](problems/entries/m/b/minimal-covers-instead-of-tilings-in-maxwell-all--bad5bde93f9f/README.md) (MathOverflow). The upstream Lean proof gives a bound for every line budget. The proof map connects private points, the column step, the gap count, and the boundary contribution.
- [Intersection of pencils in the plane](problems/entries/i/a/intersection-of-pencils-in-r2--a9cf4389882f/README.md) (MathOverflow). The catalog checks a linear bound for distinct centers. Lean checks a counterexample when centers may repeat and a quadratic bound for either case.
- [Constructing a simplex from tangent hyperplanes](problems/entries/c/a/constructing-an-n-simplex-at-the-border-of-a-n-b--a199c0f91f0d/README.md) (MathOverflow). Lean checks that a valid base can give parallel, disjoint side lines. An affine change of coordinates cannot add the missing intersection.

## Finite incidence: can the readings recover a cell?

In the prime-power model, the cells are points in a finite affine plane. Two different slope readings recover the point. This is the shared construction, not three solutions. [Exact Lean targets and checked shared result](finite-incidence/README.md).

- **Must every finite projective plane have prime-power order?** The bounded result through order 11 still needs order 10 ruled out in Lean. The published result already rules out a full family of nine orthogonal Latin squares at order 10. [Checked work and remaining steps](erdos-723/README.md).
- **Can three mutually orthogonal Latin squares exist at order 10?** Two are known. Ruling out nine doesn't rule out three. [Original catalog question and its reductions](https://lefttosolve.com/p/aist-three-mols-order-10).
- **How many orthogonal Latin squares can always be guaranteed as the order grows?** The target is one square-root lower bound for all large orders. Prime powers already have enough; the unresolved guarantee is on the other orders. A result for order 10 alone would not settle the growing-order question. [Checked reduction](erdos-724/README.md).

## Finite incidence: meeting every line with bounded multiplicity

- [Erdős 1159](problems/entries/e/7/erdos-problem-1159--71bf505a89cc/README.md): recover the original point-line moments. Lean excludes cap three for plane orders ≥5 and bounds the size at cap four. The affine chart recovers every original line count and the shared mass in each parallel class. In characteristic two, translated parabolas have exact two-point fibers at nonzero slopes; their missed directions force a field-size ceiling under a fixed cap. Three different leading coefficients instead give cap six in all finite characteristic-two field charts. An unrestricted triple gives cap six at F₁₃, but every such triple misses eighteen directions at F₁₉. The checked character-sum reduction excludes any fixed pure-quadratic family in growing odd fields under the classical Weil estimate. A uniformly bounded-cap set in every plane is still open.

## Finite affine configurations: which point patterns are forbidden?

The [configuration map](finite-affine-configurations/README.md) keeps the all-dimension size question, its dimension-eight case, spectrum structure, point-extension multiplicity, and the midpoint-triangle bound separate. They share affine relations but need different witnesses. A lower bound is not an exact maximum, and counting coefficients is not describing their arrangement.

## Binary sumsets: where is the affine flat?

- [Green 50](problems/entries/b/1/ben-green-s-open-problem-50--14ea37abe77b/README.md): more than half of one affine fiber in 5A yields its full direction in 10A. The period kernel of 8A gives complete quotient fibers in 10A; the Hamming example explains why arbitrary quotient selection is insufficient. The quotient preserves the density lower bound, and conditional Kneser growth gives codimension ≤3 for density ≥1/5. A locally dense slice of ambient mass at least 2⁻ᵏ yields codimension ≤k+3 under the same Kneser input. The same Hamming family rules out a universal dense-source-slice route; the unrestricted small-density guarantee remains open.

## Lattice polygon containment: what is the sharp area ratio?

- [Minimum-area lattice parallelogram](problems/entries/l/7/lattice-parallelogram-of-minimal-area-containing--77300c49aaf0/README.md): universal upper 4 verified, ratio 2 optimal for triangles and sufficient under cyclic quadrilateral turn conditions; finite integer search bound checked and 2,031 larger hulls tested without a counterexample. Every positive determinant enclosure reduces to a primitive chart; exact minimum integer strip width and original chord-area residue criterion checked. The hexagon improves to area 81, with computational minimum 81; determinant-one basis moves recover the five vertex-pair selection failures, with all five enclosures checked. A new hexagon formally excludes the tight-height original-chord construction, with a checked unrestricted enclosure of area 56 at doubled area 60. Exact fixed-height free-shear and lower-origin intervals checked. All 26 vertex-pair misses in 10,000 computational stress trials admit unrestricted tight-height charts. Unrestricted canonical endpoint feasibility is equivalent to the original area-budget question; admissible directions form a finite set. Parked: general sharp ratio remains unresolved.
- [Centrally symmetric lattice polytope](problems/entries/p/4/points-of-a-centrally-symmetric-lattice-polytope--4685db3401a3/README.md): closed original yes/no scope by independent Lean replay of the four-dimensional counterexample; actual 24-cell parity lattice correspondence checked.

## Counting lattice polytopes by volume

- [Counting lattice polytopes by volume](problems/entries/c/3/counting-lattice-polytopes-by-volume--30bb25bf90cd/README.md): count affine-unimodular classes, not presentations. The exact invariant and orbit admission gate are Lean checked. Entire catalog fixed-normalized-volume asymptotic replayed; finite lattice triangulation gives exact sum of integer simplex determinants, count ≤ mass with equality iff unimodular. At ordinary volume cap B at least floor(d!B) distinct diagonal simplex orbits, retaining exact lattice saturation. Bounded integer barycentric profiles give a checked uniform upper K(v)(d+2)^(v−1) at normalized cap v and v=ceil(d!B)+1 at ordinary cap B. Sharp joint growth remains separate.

## Lattice subpolytope enumeration

- [Lattice subpolytope enumeration](problems/entries/n/a/number-of-lattice-polytopes-contained-in-a-given--ae728973d917/README.md): compare full-span closed subsets, hulls and one-point deletion tree. Every admitted subset occurs at its exact depth, with unique parent. Actual extreme-vertex lower bound 2^max(0,v−d−1) and upper bound 2^m checked; computational grid replay recovers 168 outputs. Deterministic parent and per-output admission charge m(m+1) checked, with exact coordinate LP and rank tests. Closed at listed-carrier scope.

## Guarded lattice paths: do feasible sites form one component?

- [Lattice paths in polytopes](problems/entries/l/e/lattice-paths-in-polytopes--eaf13208f384/README.md): rational cutoff proof replayed; the actual finite-site graph and full guarded ball agree at radius m−1. The coordinate-jump convention is now checked: longer jumps refine into exact feasible unit walks with identical connectivity. Fixed affine lattice-chart transport now preserves every site, signed move and path budget. Closed at bounded rational relative input scope.

## Lattice tilings: can the tile be put into Voronoi form?

- [Voronoi conjecture](problems/entries/v/6/voronoi-s-conjecture-on-parallelohedra--6000492cc061/README.md): both catalog encodings are compared using exact source witnesses; one direction is unconditional and the reverse uses the Venkov–McMullen retiling theorem. The exact pullback metric and lattice-image membership reduce the candidate geometry to compatible facet scalings. The exact closed-walk criterion recovers positive scalars on each connected component precisely when zero pairings, signs and products agree. Reciprocity and spanning then give a unique symmetric bilinear form; positive definiteness follows from the checked weighted boundary-moment identity under explicit geometric inputs. The full lattice cell is recovered from oriented crossing witnesses, including the boundary via contraction. The shared dimension ≥6 goal remains open at the compatibility of facet scalings and the geometric witnesses.

## Affine images: which sets stay similar?

- [Which plane sets are similar to all their affine images?](problems/entries/w/4/which-subsets-of-the-plane-are-similar-to-all-th--4c475729dd5e/README.md) (MathOverflow). Lean checks the bounded classification and the listed parabola, parallel-line, and boundary families. The general unbounded classification remains open here. The catalog proof checks the separate parabola stabilizer question.

## Affine group actions: when can the metric be made invariant?

- [Affine endomaps and isometries of convex bodies](problems/entries/a/9/affine-endomaps-and-isometries-of-convex-bodies--96b6496f337e/README.md): the given action admits an affine isometric Hilbert realization exactly when equicontinuous. Compact closure of paired original maps and inverses retains convex-affine relations; Haar then gives invariant distances. Finite-dimensional compact convex carriers automatically supply a common modulus for all affine self-maps; the compact Hilbert cube gives a checked negative example in infinite dimensions. Closed at the exact action-level criterion and these sufficient/insufficient conditions.

## Affine almost-symmetries: which body maximizes admitted volume?

- [An affine invariant of convex bodies](problems/entries/a/a/an-affine-invariant-of-convex-bodies--a3cda68bbb80/README.md): original planar Question 3 matches the catalog. Two-way shell admission and exact conjugacy, inverse, composition budget, matrix invertibility, symmetric-core reduction and integral monotonicity verified. Full planar comparison independently replayed and exact definitions joined. Closed at planar Question 3; other five original questions remain distinct.

## Affine compatibility: can the local maps be glued?

- [When do compatible affine maps glue?](problems/entries/n/0/necessary-and-sufficient-conditions-for-affine-m--01bc0c483e78/README.md): the exact overlap-relation span equals the lost-relation kernel on the marked point span precisely when all overlap-compatible local affine maps admit a global extension. Original criterion replayed and independent quotient-recovery proof checked; no convexity required. Exact finite spanning witnesses and matrix rank gate rank(O)+rank(TP)=rank(P) checked; a connected pair of convex intervals is insufficient. Closed at original criterion and finite-rank refinement scope.

## Binary affine covers: which omission can be retained?

- [Covering all but k points](problems/entries/c/5/covering-all-but-k-points-with-affine-subspaces--5b0fb4f55882/README.md): for a fixed omitted set B, the entire avoiding family determines attainability pointwise; feasible cover sizes form a consecutive interval. Exact catalog inclusion-exclusion count replayed, same-size gates transport under affine automorphisms. Rank-one binary case: every k except 2ⁿ−1 is attainable, minimum ⌈(2ⁿ−k)/2⌉. Rank zero has a unique singleton cover for every k. General capacity and exact one-flat shape gate checked; binary flat membership exactly cardinality plus displacement closure. Four-point plane and basis differ at identical omitted count; hyperplanes give minimum codimension of nonempty omitted flat, and two if omission is empty. Exact finite general criterion checked; higher-rank formulas remain separate.
- [Half-partition affine flats](problems/entries/d/7/disjoint-union-of-affine-subspaces-contains-a-la--73b4b9d4d24a/README.md): original superlogarithmic guarantee refuted; two disjoint binary d-flats merge into a (d+1)-flat exactly when their direction subspaces agree.

## The rest of the intake

[Initial affine-shape audit](affine-audit/README.md) records evidence and gaps for the frozen inventory. [The new statement notes](affine-audit/SHAPE-NOTES.md) group binary sumsets and distinguish pure incidence from metric circle counting.

The [catalogue snapshot](intake-2026-12-20/README.md) records what has a proof, needs a Lean statement, or needs review. It is not a count of independent questions. The groups above are the statement-level comparisons checked so far; the rest still needs that pass. Do not sort it by title or call two entries duplicates because they share a family.

## Affine approximation and original integer addresses

- [Khintchine divergence on affine subspaces](problems/entries/a/f/a-khintchine-type-theorem-for-affine-subspaces--fce2358122ae/README.md): fixed denominator residual splits into the transported continuous error and integer row mismatch. Exact membership and row budget checked, including reversible integral translation. Rational coefficients have a common denominator; lifted witnesses produce (Ke,Te) and unbounded positive denominators. Monotone block comparison, capped scaling and exponent reduction preserve nonsummability; Euclidean graph dimension, null-set transfer and catalog positive denominators checked; rational graph branch conditional on classical Khintchine. Rational tilt with real offset transfers coordinate hits at the ambient exponent; for free dimension at least two RSS supplies the metric input. Known strict exponent cases separated from convergence results; unrestricted divergence parked.
