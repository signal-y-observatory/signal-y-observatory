# Voronoi's conjecture on translational tilings by convex polytopes

## Original question

- [Original source](https://en.wikipedia.org/wiki/Voronoi_diagram)
- [Catalog statement and evidence](https://lefttosolve.com/p/wp-voronoi-diagram)
- [Pinned Lean statement](https://github.com/lefttosolve2/open-math-agents/blob/3211839da681b6e2eb741bb15065194e640d95f4/statements/wp-voronoi-diagram.lean)

Same original question as [this record](../../6/voronoi-s-conjecture-on-parallelohedra--6000492cc061/README.md). Both source statements and proof statuses are retained; the common mathematical work is now in the linked parent.

## Affine shape

Reviewed against the original statement.
**Shape:** Affine changes of coordinates.

[Existing shape notes or Lean work](../../../../../PROBLEMS.md).

## Current checkpoint

The first formulation permits arbitrary translation sets; the parent starts with a lattice. Venkov–McMullen supplies a lattice retiling of the original tile, not a proof that the original translation set is a lattice. The board marks the retiling reduction H1 proved; H2 remains open. [The shared checked correspondence](../../6/voronoi-s-conjecture-on-parallelohedra--6000492cc061/VoronoiTilingCorrespondence.lean) proves the exact transfer of coverage, disjoint interiors and the affine-Voronoi target, using H1 as an explicit input for the reverse direction. The two conjectures share one high-dimensional obligation. The [metric pullback check](../../6/voronoi-s-conjecture-on-parallelohedra--6000492cc061/VoronoiMetricPullback.lean) now gives the exact distance inequalities before and after the affine change, and the necessary reciprocity of facet scaling. The [closed-walk criterion](../../6/voronoi-s-conjecture-on-parallelohedra--6000492cc061/VoronoiFacetCycles.lean) characterizes exactly when positive scalar weights can be recovered from the supplied reciprocal pairings; it does not prove the existence of the common positive-definite metric. [The symmetric-form recovery](../../6/voronoi-s-conjecture-on-parallelohedra--6000492cc061/VoronoiSymmetricForm.lean) constructs exactly one symmetric bilinear form for fixed reciprocal scalings and spanning facet displacements, with a separate exact test for positive definiteness. [Facet-moment recovery](../../6/voronoi-s-conjecture-on-parallelohedra--6000492cc061/VoronoiFacetMoment.lean) verifies that positive areas and the exact boundary moment force a positive-definite form, conditional on the actual geometric partition and compatible positive scales. [Full tile recovery](../../6/voronoi-s-conjecture-on-parallelohedra--6000492cc061/VoronoiTileRecovery.lean) composes oriented neighboring facet comparisons and extends them to boundary points; it recovers the complete metric cell under explicit crossing-path witnesses. The general scales and high-dimensional conjecture remain open.

## Next checkpoint

Continue under the [parent record](../../6/voronoi-s-conjecture-on-parallelohedra--6000492cc061/README.md); no separate orbit for the duplicate goal.
