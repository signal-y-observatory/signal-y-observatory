# Erdős Problem 506

## Original question

For n ≥ 4 distinct planar points, neither all collinear nor all on one circle, minimize the number of distinct circles containing at least three selected points. Count each circle once, not each triple. Without the collinearity exclusion the minimum is zero.

- [Original source](https://www.erdosproblems.com/506)
- [Catalog statement and evidence](https://lefttosolve.com/p/Erdos506.erdos_506)
- [Pinned Lean statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/506.lean#L66)

## Affine shape

Reviewed against the original statement.
**Shape:** Affine configurations with metric constraints.

[Existing shape notes or Lean work](../../../../../affine-audit/SHAPE-NOTES.md).

## Current checkpoint

The [October 2026 short proofs by Cambie, Paliy and Wrona](https://arxiv.org/html/2610.18918v1) report the complete classification under Elliott's nondegeneracy convention:

- n = 6, 7, 8: 8, 11, 17 circles respectively.
- n = 4, 5 or n ≥ 9: 1 + choose(n−1,2) − floor((n−1)/2).

The short paper proves the eight-point case and n ≥ 15, referring to separate work for other cases. [Wrona's full Lean review package at f647646](https://github.com/rafalwronapl/erdos506-review-package-2026-08-16/tree/f647646e77e48c10cf7928d5203214b520537506) contains the original-style set-based `IsLeast` endpoint, with an explicit piecewise numerical target. Its authors report a standard-axiom audit under Lean 4.30.0. The endpoint and target were inspected here; the full 445-file package has not been rebuilt locally. An [external December 1 audit](https://isitsolved.com/journal/2612.00593/three-stale-lean-entries-the-erdos-506-circle-minima-and-the) reports an 8,893-job build and matching the original full and small-range types with its [actual Lean adapter](https://isitsolved.com/files/8b228d47389e99e49d4cca89f1186ab37c42158712bf98cb6d00fdfe2069e0cf/Erdos506CatalogueCheck.lean). The adapter was inspected; its count-definition equality is reflexivity. This is external verification evidence, not a local build receipt. [Wang's August preprint](https://arxiv.org/abs/2608.19844) was withdrawn in December; it is not the sole basis for the classification.

The [December 21 catalog proof](https://github.com/lefttosolve2/open-math-agents/blob/48ce8e5048095187468350922368d926887d25c5/proofs/Erdos506.erdos_506.lean) uses the explicit large-n formula and a finite algebraic sampling count for n ≤ 393. Its answer is not simplified to the piecewise numerical formula; this distinction is retained, not treated as a new solution. The board reports kernel acceptance pending statement review.

### Checked movement: centered circle to affine line

Fix a selected point as origin. For q = (x,y) ≠ 0, invert q to q/(x²+y²). A circle through the anchor has equation x²+y² = ax+by and positive squared radius (a²+b²)/4 when (a,b) ≠ (0,0). It becomes the affine line aX+bY=1, which misses the anchor. Lines through the anchor retain their equation. Inversion twice recovers the original point; no two selected points are identified. For every set of non-anchor selected points, the complete circle trace is carried exactly onto the corresponding line trace.

[CircleInversion.lean](CircleInversion.lean) checks twelve declarations at trust level zero in Lean 4.33.1, with only standard Lean axioms. The operation is nonlinear on the original plane; the resulting line incidence is affine. This is an exact membership bridge, not a proof of the extremal circle-count classification.

### Same minimum, different expressions

The two pinned source endpoints quantify over exactly the same Euclidean plane, finite sets of size n, exclusion of all-collinear and all-concyclic sets, and the same set-based count of distinct spheres meeting at least three selected points. Wrona's `erdos_506` returns the explicit numerical target; the landed catalog `circleSmall` returns the number of thresholds k < n³ with no qualifying sample. The catalog's `OMA.answer` uses that finite expression through 393.

Both endpoints assert leastness in the same set of attainable counts. Each gives an actual attaining set and a lower bound on all attainable counts. Apply each lower bound to the other attainment witness: the two values are equal. No finite search needs to be evaluated. Moreover the catalog's semantic threshold equivalence makes the failed thresholds precisely the initial interval below the least value. The range restriction and the upper cutoff n³ are retained; the comparison is for n ≥ 4 only. Above 393 the formulas agree directly.

[CircleMinimumComparison.lean](CircleMinimumComparison.lean) checks nine declarations at trust level zero in Lean 4.33.1. It uses the two external geometric leastness statements and the sampling semantic equivalence as explicit hypotheses; it does not import or independently replay either full geometric proof. The check preserves the exact attained-count set, recovers the original existence witness, and verifies the values at n = 4 through 9: 3, 5, 8, 11, 17, 25.

## Status

Closed at the original nondegenerate question's mathematical scope by the existing numerical classification and its external verification evidence. The catalog's finite-search expression agrees by the checked comparison; the board's statement-review status is not changed here. The stronger no-three-collinear variant has different minima. The local certificates concern inversion and endpoint correspondence, not a new geometric classification.

## Next checkpoint

Move to the next distinct affine problem. Reopen this record only for a concrete discrepancy in the original hypotheses or verified source.
