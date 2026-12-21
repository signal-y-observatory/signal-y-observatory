# What happens to the two sides of the parabola?

For a point (x,y), keep the signed quantity H(x,y) = y − x². Its sign says
whether the point is above, on, or below the standard parabola. This is not
Euclidean distance to the curve.

The change of parameter from the [curve proof](PARABOLA-IMAGES.md) extends to
the whole plane:

    T(x,y) = (k + hx, k² + 2khx + h²y).

It satisfies H(T(x,y)) = h² H(x,y). Because h is nonzero, the multiplier is
positive and every sign is preserved. The map also has an explicit inverse:
solve for x from the first coordinate, then for y from the second. This
shows that each region maps **onto** itself, not merely into it.

Given an invertible affine map A, the same plane similarity G from the curve
construction satisfies G = A ∘ T everywhere. Therefore G and A have identical
images of the open region above the curve, the open region below it, and the
entire complement. In a tilted or reflected image, “above” means the image
of the original above-region under A, not necessarily higher on the page.

[ParabolaRegions.lean](ParabolaRegions.lean) checks the height identity,
surjectivity, and the three image equalities with one common similarity.
These are the examples discussed in the
[original question](https://mathoverflow.net/questions/375339/which-subsets-of-the-plane-are-similar-to-all-their-affine-images).
This does not classify all unbounded subsets.

To replay, copy `AffineStretch.lean`, `AffineParabola.lean` and
`ParabolaRegions.lean` to the same temporary folder. From the pinned mathlib
checkout, enter `lake env bash`, change to that folder, and run:

```sh
export LEAN_PATH="$PWD:$LEAN_PATH"
lean --trust=0 -o AffineStretch.olean AffineStretch.lean
lean --trust=0 -o AffineParabola.olean AffineParabola.lean
lean --trust=0 ParabolaRegions.lean
```
