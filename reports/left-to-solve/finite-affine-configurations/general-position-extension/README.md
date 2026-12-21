# What can one new point complete?

[Original question and discussion](https://mathoverflow.net/questions/491610/a-question-about-m-general-sets-in-mathbbf-qn) · [Left to Solve](https://lefttosolve.com/p/mo-491610) · [Finite affine configurations](../README.md)

Fix an m-general set A in an affine space over a field with q elements.
That means no (m−2)-flat contains m points of A. Add an outside point p.
The original post asks whether the number of whole (m−2)-flats contained
in the enlarged set can be the same positive number at every outside point.

## Whole flats

A full (m−2)-flat has q^(m−2) points by its affine coordinate chart. At
most m−1 of those points were in A, and adding p contributes at most one.
So a completion requires q^(m−2) ≤ m. For q > 2 and m ≥ 3, that leaves
only q = m = 3. The new point and exactly two old points make a ternary
line. This is necessary even for one completion; it is not a uniformity
proof. It does not restrict the ambient dimension to one.

[FlatCompletionSize.lean](FlatCompletionSize.lean) checks the coordinate
count from a finite chart, the exact identity between the old points on
the flat and the flat with p removed, and the arithmetic restriction.
The obstruction matches the whole-flat argument in the source answer.

## A different count in the discussion

Counting dependent m-point subsets is not the same as counting whole
flats. Over the field of five elements, take A = {(0,0), (0,1), (1,0)}
and p = (0,2). There is now a collinear triple but no complete line:
the enlarged set has only four points, and a line has five. Lean checks
this finite distinction. The ternary restriction above is only for
whole flats, not for the broader dependent-subset question. The [pinned
catalog definition of multiplicity](https://github.com/lefttosolve2/open-math-agents/blob/3211839da681b6e2eb741bb15065194e640d95f4/statements/mo-491610.lean#L22-L26)
counts the dependent subsets. Its existence result and the whole-flat
restriction are different statements.

## Ternary existence witness

[The verified nine-point witness](TERNARY-WITNESS.md) gives exactly two
distinct completed lines at every one of the 18 outside points. The
[Lean check](TernaryExtension.lean) uses the coordinates in the source
answer and checks that no line was already in the nine-point set.
Both existence readings agree on this particular example.

## General ternary count

[The pair count](TERNARY-PAIR-COUNT.md) checks that removing the outside
point from a completed line recovers exactly one unordered old pair.
Every pair belongs to exactly one such fiber. Thus the sum of outside
multiplicities equals the number of unordered old pairs, with no
uniformity assumption. [Lean proof](TernaryPairCount.lean).

## Screen candidate sizes

[The size screen](TERNARY-SIZE-SCREEN.md) combines divisibility with
disjoint endpoint pairs at each outside point. Lean rules out all
sizes in the ternary plane. In the 27-point space only (size,
multiplicity) = (9,2) or (14,7) passes this test. The nine-point
example is checked; passing the arithmetic does not establish a
14-point cap.

## The 27-point case closes

[The saturation obstruction](TERNARY-SATURATION.md) rules out size 14.
Pairing every old point at two different outside points forces a
nonzero translation of the cap into itself and hence a whole line.
[Lean](CapSaturation.lean) checks that only size 9 and multiplicity 2
remain in the 27-point space, with existence verified above.

This is a classification of the possible size and multiplicity in
that space, not of cap shapes up to equivalence or of larger dimensions.
The next catalog checkpoint is the [midpoint-triangle bound](https://lefttosolve.com/p/mo-362228).

Replay this file from a mathlib checkout with Lean 4.33.1 and mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`:

```sh
lake env lean --trust=0 /path/to/FlatCompletionSize.lean
```
