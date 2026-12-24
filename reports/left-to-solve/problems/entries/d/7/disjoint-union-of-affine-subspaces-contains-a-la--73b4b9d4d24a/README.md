# Disjoint union of affine subspaces contains a larger affine subspace

## Original question

For a function d(n) growing faster than log n, partition the binary n-cube into affine flats of dimension d(n). Must the union of every selected half of the partition contain a flat of dimension d(n)+1? The intended range has d(n)<n so the half is meaningful. This is the question of Alex Golovnev, not the exact-omission cover problem.

- [Original source](https://mathoverflow.net/questions/291088)
- [Catalog statement and evidence](https://lefttosolve.com/p/mo-291088)
- [Pinned Lean statement](https://github.com/lefttosolve2/open-math-agents/blob/3211839da681b6e2eb741bb15065194e640d95f4/statements/mo-291088.lean)
- [Pinned refutation](https://github.com/lefttosolve2/open-math-agents/blob/3211839da681b6e2eb741bb15065194e640d95f4/proofs/mo-291088.lean), credited to AgenticEdge-CA

## Affine shape and original result

The cells are actual affine flats of equal dimension and disjoint membership, but their directions can vary. Their partition covers the whole original cube. Selecting half changes the allowed membership, not the ambient carrier. The requested larger flat must be contained in this exact union; neither equal cardinality nor an unrestricted ambient affine span provides that witness.

The catalog refutes the original superlogarithmic guarantee. Its multiplexer construction handles small codimension, with distinct address-dependent affine constraints. In the larger-codimension construction a field-chart reading u/t, with t nonzero, labels affine fibers; different slopes give transverse directions. A sufficiently large affine flat must meet many slopes, and the counting argument selects a half of the labels excluding every such candidate. The original proof combines the two ranges for any proposed d(n) that grows faster than log n.

Pinned source blobs d09d73f19ccc145e1c8263b7b3dba571940142cb (statement) and 31a4ba431053d6b0e3aa1e1bed5c3f04f3c0fcbf (proof). Independently replayed in Lean 4.33.1 at trust zero with the exact proposition as a definition rather than its imported placeholder; original proof bodies unchanged. Nine endpoints, including the full refutation, passed with only standard axioms, no warnings. Replay source SHA-256 ec3eba8db80e11e613bdfc364c2e045aec182a4f6f69fdb28cca797462fae0cf; log b2bd923e5fe96dcfee217576fe413e66858f2f8c550da72e793621d5b132042a. The catalog refutation is credited upstream, not a new result here.

## A parallel family does admit the larger flat

If two disjoint cells S and T have the same direction, choose actual anchors x∈S and y∈T. The locked displacement y−x recovers T exactly as S+(y−x). Since the field has characteristic two, adding this displacement twice returns to the original cell. The union is closed under the original ternary affine operation and has exactly twice the number of points. Thus it is an affine flat one dimension larger.

In a parallel partition with at least four cells, every selected half contains at least two cells. These two original cells alone witness the larger flat, without adding any site outside the selected union. This is a restricted positive result; the unrestricted partition allows nonparallel directions and is refuted.

[AffinePartitionParallel.lean](AffinePartitionParallel.lean) reuses the [exact binary affine membership gate](../../../c/5/covering-all-but-k-points-with-affine-subspaces--5b0fb4f55882/AffineCoverRankTwo.lean). Nine declarations passed at trust zero: original affine dimension equivalence, translation membership recovery, common-direction translation, doubling under disjointness and exact inclusion in the selected half. The four original dependency sources were rebuilt under trust zero. Source SHA-256 9fe5ff99fc70d175401dea2f8936d3a5415b24044961b6a1ef3f197aaa5a9c8d; log 0d259f1ba60dc4d412a59406d9629d206b28102bf961abdc0b247910b713d347.

Joined replay uses the actual catalog definitions, and checked three endpoints: exact equivalence with the previous actual affine-flat family, the restricted parallel-half theorem in the original partition encoding, and the original refutation. Source SHA-256 6c9e3340a2f4375967d71b7d9a3761cada5776063e5a8f009ee703d1cd610e46; log ba51b38795119eeb3b54813412edea771fda42ed360aa7197130e5e2affb9f9d. No warnings, no nonstandard axioms. No external submission.

## Exact two-cell merge

Two disjoint binary d-flats form a single (d+1)-flat **if and only if** their direction subspaces agree.

For the reverse direction, take any displacement a−b from the first cell and an actual anchor y in the second. Closure of the union places a−b+y in one of the two cells. It cannot lie in the first: reversing that displacement within the first would place y there, contradicting disjointness. It therefore lies in the second, and subtracting y recovers the same direction in the second cell. Swapping the cells proves equality of directions. The previous common-direction translation and doubling theorem proves sufficiency.

[AffinePartitionMerge.lean](AffinePartitionMerge.lean) checks six declarations, including both directions of the exact criterion in the actual affine-flat inventory. All five preceding dependency sources were rebuilt and the new source passed Lean 4.33.1 at trust zero with only standard axioms and no warnings. Source SHA-256 88f3c097c7b5b67194307761ae44cf41849d0c4d5e0707a4f57882d2c9d111ab; log 913efcd05e93be18a328945e65edf4e2c05d45949b8d4defabb49eef51c01394. A nonparallel pair cannot itself be the larger flat; this does not exclude a larger flat intersecting more than two nonparallel cells.

## Status

Original question resolved negatively by the credited catalog refutation. The restricted parallel case and exact two-cell merge criterion are verified. No external submission.
