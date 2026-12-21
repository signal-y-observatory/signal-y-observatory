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

## Next checkpoint

Check whether the same similarity transports the regions above and
below the parabola, and hence its complement. Leave the general
unbounded classification open.
