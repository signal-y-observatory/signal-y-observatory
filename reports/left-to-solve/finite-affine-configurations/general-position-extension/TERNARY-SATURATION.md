# Why the 14-point candidate fails

The [size screen](TERNARY-SIZE-SCREEN.md) leaves two possibilities in
the 27-point ternary space. The nine-point case has a verified witness.
At size 14, every outside point would complete seven lines.

Fix one such point p. The seven disjoint old pairs would use all 14
points. For each old point x its partner is −p − x, so reflection about
p takes every point of the cap back into the cap.

Now choose any two distinct outside points p and q. Reflect first at
q, then at p:

    x → −q − x → x + (q − p).

This is translation by the nonzero displacement d = q − p. If x is an old
point, then x + d and x + d + d are old points too. Over the ternary field,
d + d = −d, so x, x + d, and x − d form a whole line inside the cap.
That contradicts the cap condition.

[CapSaturation.lean](CapSaturation.lean) checks the reflection and line
argument under the one equation d + d = −d. It also checks the general
strict bound 2k < |A| for a nonempty cap with uniform multiplicity and
at least two outside points. Together with the size screen, this
leaves **only size 9 and multiplicity 2** in the 27-point space, under the
original requirement of at least three old points. It does not show
that all such nine-point caps are equivalent, or classify larger
ambient dimensions.

To replay, copy the three Lean files to one temporary folder.
From the pinned mathlib checkout, enter `lake env bash`, change to
that folder, and run:

```sh
export LEAN_PATH="$PWD:$LEAN_PATH"
lean --trust=0 -o TernaryPairCount.olean TernaryPairCount.lean
lean --trust=0 -o CapSizeScreen.olean CapSizeScreen.lean
lean --trust=0 CapSaturation.lean
```
