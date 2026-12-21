# The bounded classification

A bounded subset of the real plane is similar to every invertible affine image
of itself **if and only if it is contained in a line**. Empty sets and
singletons are included. The [original question](https://mathoverflow.net/questions/375339/which-subsets-of-the-plane-are-similar-to-all-their-affine-images)
already lists subsets of a line as examples. This check closes the bounded
case, not the unbounded classification.

## Match the direction

Write points on the line as o + t v, where v is nonzero. Under an invertible
affine map, o moves to o' and v moves to a nonzero vector w. Choose the
rotation and uniform scale that take v to w, then place the origin of the
move at o'. This one plane similarity agrees with the affine map at every
parameter t. The set of permitted t values does not change, even if the
subset is disconnected.

In coordinates, use the matrix with rows (α, −β) and (β, α), where
α = (v · w)/|v|² and β = det(v,w)/|v|². It takes v to w and multiplies
every squared distance by the same positive number α² + β². Thus the
similarity applies to the whole plane, not just to selected sample points.

## Close the converse

If a bounded set passes the all-affine-images test, the [stretch
obstruction](BOUNDED-STRETCH.md) rules out a noncollinear triple. If the set
has two distinct points, every other point lies on the line they determine;
if it has fewer, a containing line can be chosen directly.

[AffineLineCase.lean](AffineLineCase.lean) checks the line match,
the set-image equality, and the bounded equivalence using
[AffineStretch.lean](AffineStretch.lean).

To replay, copy both Lean files to a temporary folder. From a mathlib
checkout at the revision in the problem README, open `lake env bash`, change
to the temporary folder, and run:

```sh
lean --trust=0 -o AffineStretch.olean AffineStretch.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean --trust=0 AffineLineCase.lean
```
