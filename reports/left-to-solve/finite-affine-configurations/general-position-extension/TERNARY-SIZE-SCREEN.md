# Screen the size before looking for a cap

Fix a ternary affine space with N points and a proper cap A with a points.
Assume a ≥ 3 as in the original problem. If every outside point completes
the same positive number k of whole lines, the checked
[pair identity](TERNARY-PAIR-COUNT.md) gives

    (N − a) k = choose(a, 2).

So N − a must divide the number of unordered old pairs. This is a
necessary condition before doing any search for a configuration.

## One more restriction from the geometry

Fix a single outside point p. Two old pairs that complete at p cannot
share an endpoint x: their other endpoint must be −(p+x). Thus the pairs
at p are disjoint. They use 2k of the old points, which gives 2k ≤ a.
At equality they use all the old points, not merely the right number of
lines. [CapSizeScreen.lean](CapSizeScreen.lean) checks disjointness,
the count of endpoints, and this equality case.

## What survives

The finite arithmetic check uses a ≥ 3, a < N, k > 0, the divisibility
equation, and 2k ≤ a. It checks every integer choice in the finite range.

| Ternary space | N | Surviving (a,k) |
| --- | ---: | --- |
| Plane | 9 | None |
| Three-dimensional space | 27 | (9,2), (14,7) |

The nine-point case has a [verified witness](TERNARY-WITNESS.md).
The 14-point case passes only this screen. It would use every old point
in the pairs at every outside point. The subsequent
[saturation check](TERNARY-SATURATION.md) rules it out: two distinct
complete pairings force a full line inside the cap.

To replay, copy this Lean file and [TernaryPairCount.lean](TernaryPairCount.lean)
to the same temporary folder. From the mathlib checkout pinned in the
[problem README](README.md), enter `lake env bash`, change to that folder,
and run:

```sh
export LEAN_PATH="$PWD:$LEAN_PATH"
lean --trust=0 -o TernaryPairCount.olean TernaryPairCount.lean
lean --trust=0 CapSizeScreen.lean
```
