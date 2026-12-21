# Count every completed ternary line once

Let A be a finite cap over the ternary field: no entire three-point
line lies in A. For an outside point p, let mult(p) be the number of
whole lines contained in A ∪ {p}.

## The correspondence

An unordered pair {x,y} of distinct points in A has one third point
p = −(x+y). This is the only point that completes the ternary line
through the pair. It is outside A, because otherwise that line would
already lie in A.

In the other direction, a line completed at p has exactly two old
points. Remove p to recover the pair. Inserting p back recovers the
line. The source is the unordered pair, not an ordered traversal in
either direction, and different lines ending at the same outside
point remain distinct.

## The count

Grouping the pairs by their third point gives

    sum of mult(p) over p outside A = |A| choose 2.

This does not require a uniform count. If every outside point has the
same multiplicity k, it gives

    (number of outside points) × k = |A| choose 2.

For the nine-point witness this reads 18 × 2 = 36. The identity alone
does not prove that a given cap has uniform multiplicity. It is the
ternary identity discussed in the [source answer](https://mathoverflow.net/questions/491610/a-question-about-m-general-sets-in-mathbbf-qn).

[TernaryPairCount.lean](TernaryPairCount.lean) checks the correspondence,
each fiber's count, and the sum. The statements work in any finite
additive commutative group with d + d = −d, which includes every
finite-dimensional ternary affine space in coordinates. In this
setting each line has three points; do not reuse this count for
dependent triples or whole lines over a larger field.

From the pinned mathlib checkout used for the other checks:

```sh
lake env lean --trust=0 /path/to/TernaryPairCount.lean
```
