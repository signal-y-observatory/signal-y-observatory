# Which subsets of the plane are similar to all their affine images?

[Original question](https://mathoverflow.net/questions/375339/which-subsets-of-the-plane-are-similar-to-all-their-affine-images) · [Left to Solve](https://lefttosolve.com/p/mo-375339) · [Affine problem map](../../../../../PROBLEMS.md)

The question asks which planar sets are similar to their images under every
invertible affine map. The parabola is an example. The [catalog's formal
statement](https://github.com/lefttosolve2/open-math-agents/blob/3211839da681b6e2eb741bb15065194e640d95f4/statements/mo-375339.lean)
instead checks the maps that preserve the parabola itself and how they
compose. That answers the addendum, not the whole question.

## Bounded sets not contained in a line

One sufficiently large horizontal stretch rules out every such set.
Squared distances and squared triangle areas cannot both obey the same
similarity scale after the stretch. The [bounded stretch
argument](BOUNDED-STRETCH.md) keeps the exact pair and triangle witnesses and
gives an explicit stretch factor.

[AffineStretch.lean](AffineStretch.lean) states the all-affine-images
property and checks this obstruction. It uses the existence of a uniform
distance bound and a noncollinear triple, with no convexity, closedness,
or measurability assumption. Unbounded sets, including the parabola, are
outside this result.

Replay in a mathlib checkout with Lean 4.33.1 and mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`:

```sh
lake env lean --trust=0 /path/to/AffineStretch.lean
```

## Bounded classification

A bounded set passes the test exactly when it is contained in a line.
[AffineLineCase.lean](AffineLineCase.lean) constructs a plane similarity
matching the affine map everywhere on that line and combines it with the
stretch obstruction. [Bounded classification](BOUNDED-CLASSIFICATION.md)
gives the direction match and replay instructions.

## An unbounded example: the parabola

[AffineParabola.lean](AffineParabola.lean) checks that every invertible
affine image of the parabola is its image under a plane similarity.
The proof shifts the curve parameter, matches two perpendicular
directions, and recovers every parameter in the image.
[Parabola images](PARABOLA-IMAGES.md) gives the construction and replay
instructions. This is distinct from finding the maps that fix the graph.

## The two sides and the complement

The curve's change of parameter extends to the whole plane. It multiplies
the signed height relative to the graph by a positive number, so it cannot
swap the sides or turn a point off the curve into a point on it.
[ParabolaRegions.lean](ParabolaRegions.lean) checks that one similarity
matches the affine images of both open sides and the entire complement.
[Regions and replay](PARABOLA-REGIONS.md) gives the exact transformation.

## Whole parallel lines at arbitrary offsets

One similarity matches the affine image of every whole line in the
family, with no restriction on the set of offsets. The change that
relates the two maps acts along each line and is onto that line.
[ParallelLines.lean](ParallelLines.lean) checks the common map and the
normal reading for every offset. [Construction and replay](PARALLEL-LINES.md).

## Arbitrary boundary points

[BoundaryPoints.lean](BoundaryPoints.lean) gives one similarity that agrees
with the affine map on every boundary point and has the same image on each
whole open side. It therefore covers both the half-plane with selected
boundary points and the complement of a line with selected points restored.
[Boundary construction and replay](BOUNDARY-POINTS.md).

## Scope

The bounded classification and the listed examples are checked here. The
general unbounded classification is not proved. The next catalog checkpoint
is [general-position extension multiplicity](https://lefttosolve.com/p/mo-491610)
in the [finite affine configurations map](../../../../../finite-affine-configurations/README.md).
