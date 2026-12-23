# Problem map by affine structure

[Individual problem READMEs](problems/README.md) give every frozen entry its own editable checkpoint. The unit of work is the original mathematical question. Keep a variant underneath its question. When two entries ask the same thing, work on that question once. When two questions use the same affine structure but ask for different results, share the construction and keep both goals.

[Repository-wide affine proof map](../../proofs/README.md) groups shared operations across all projects; the original problem and its remaining obligation stay here.

## Convex combinations and metric conditions

The hull and midpoint constructions use affine combinations. Angle, norm, and volume need additional Euclidean or metric information. These are separate original questions.

- [Triangle in the unit disk](problems/entries/a/6/a-question-on-triangles-in-the-disk--6fdb89b6e044/README.md) (MathOverflow). Lean proves the angle bound for every point in the triangle except the anchor, where its denominator is zero.
- [Intersection of two ℓ¹ balls](problems/entries/l/f/lower-bound-on-the-intersection-of-l1-n-balls--f6d6121b0608/README.md) (MathOverflow). Lean checks a volume lower bound using a cube centered at the midpoint. The bound is not claimed to be sharp.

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

- [Erdős 1159](problems/entries/e/7/erdos-problem-1159--71bf505a89cc/README.md): recover the original point-line moments. Lean excludes cap three for plane orders ≥5 and bounds the size at cap four. A uniformly bounded-cap set in every plane is still open.

## Finite affine configurations: which point patterns are forbidden?

The [configuration map](finite-affine-configurations/README.md) keeps the all-dimension size question, its dimension-eight case, spectrum structure, point-extension multiplicity, and the midpoint-triangle bound separate. They share affine relations but need different witnesses. A lower bound is not an exact maximum, and counting coefficients is not describing their arrangement.

## Binary sumsets: where is the affine flat?

- [Green 50](problems/entries/b/1/ben-green-s-open-problem-50--14ea37abe77b/README.md): more than half of one affine fiber in 5A yields its full direction in 10A. The period kernel of 8A gives complete quotient fibers in 10A; the Hamming example explains why arbitrary quotient selection is insufficient. The quotient preserves the density lower bound, and conditional Kneser growth gives codimension ≤3 for density ≥1/5. A locally dense slice of ambient mass at least 2⁻ᵏ yields codimension ≤k+3 under the same Kneser input. The same Hamming family rules out a universal dense-source-slice route; the unrestricted small-density guarantee remains open.

## Lattice tilings: can the tile be put into Voronoi form?

- **Is every parallelohedron affinely equivalent to a lattice Voronoi cell?** The two listings [here](https://lefttosolve.com/p/wp-in-parallelohedron) and [here](https://lefttosolve.com/p/wp-voronoi-diagram) give the same original question. The two Lean encodings still need a verified correspondence. Work from the question once; keep both statements as evidence.

## Affine images: which sets stay similar?

- [Which plane sets are similar to all their affine images?](problems/entries/w/4/which-subsets-of-the-plane-are-similar-to-all-th--4c475729dd5e/README.md) (MathOverflow). Lean checks the bounded classification and the listed parabola, parallel-line, and boundary families. The general unbounded classification remains open here. The catalog proof checks the separate parabola stabilizer question.

## The rest of the intake

[Initial affine-shape audit](affine-audit/README.md) records evidence and gaps for the frozen inventory. [The new statement notes](affine-audit/SHAPE-NOTES.md) group binary sumsets and distinguish pure incidence from metric circle counting.

The [catalogue snapshot](intake-2026-12-20/README.md) records what has a proof, needs a Lean statement, or needs review. It is not a count of independent questions. The groups above are the statement-level comparisons checked so far; the rest still needs that pass. Do not sort it by title or call two entries duplicates because they share a family.
