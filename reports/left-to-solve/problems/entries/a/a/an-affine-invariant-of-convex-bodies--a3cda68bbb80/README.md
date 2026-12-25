# An affine invariant of convex bodies

## Original question

For a compact convex body K in real n-space with the chosen interior
point placed at the origin, and a budget λ ≥ 1, consider invertible
linear maps whose images of K lie between K/λ and λK. Let R(K,λ) be
that set of maps and ρ(K,λ) its Haar measure, with density
|det A|^(-n) in matrix coordinates. Question 3 asks whether ellipsoids
maximize this quantity, at least in two dimensions.

- [Original question](https://mathoverflow.net/questions/160754/an-affine-invariant-of-convex-bodies)
- [Catalog statement and evidence](https://lefttosolve.com/p/mo-160754)
- [Pinned Lean statement](https://github.com/lefttosolve2/open-math-agents/blob/3211839da681b6e2eb741bb15065194e640d95f4/statements/mo-160754.lean)
- [Pinned planar proof](https://github.com/lefttosolve2/open-math-agents/blob/3211839da681b6e2eb741bb15065194e640d95f4/proofs/mo-160754.lean)

The original has six distinct questions. The catalog proposition is
specifically Question 3 in dimension two, not the simplex minimum,
the local asymptotics, the general higher-dimensional analogue, or
the separate turning/homotopy invariant.

The matching proposition is ρ(K,λ) ≤ ρ(D,λ), for every planar compact
convex K with 0 in its interior, all λ ≥ 1, and closed unit disk D.
It uses exactly the two original containments and the density
|det A|^(-2), over the original real 2×2 matrix coordinates.
The statement and proof blobs at the cited commit are
89361ee4b5f1271d6c529f55b9dceff695fbfe0a and
4315a0905d26d4b759fce8131e82043aee245186 respectively.
The 9,396-line catalog proof is credited there to Shubham Milind Phal
and Gemini (adapted Apache-2.0 source). It proves comparison separately
for both determinant signs, reducing to centrally symmetric bodies and
then comparing determinant/trace fibers. The full proof has now been independently replayed at trust zero.

## Affine shape

**Move:** transport the whole pointed body and its admissible maps to
another affine chart. **Fixed:** the selected point, scale budget, both
inclusions, source/target membership and the actual inverse.

With S invertible, applying S to the two original containments gives
the exact shell correspondence T ↦ S T S⁻¹ on S(K); the inverse change
recovers T. This is the forward conjugacy order, regardless of how a
change of basis is named. Moving the chosen point p to q by
x ↦ q + S(x−p) and subtracting q gives the same centered chart.
Haar/measure transport is a separate requirement from exact membership.

## Checked work

[AlmostSymmetryShell.lean](AlmostSymmetryShell.lean) establishes:

- The two inclusions are equivalent to a single budget shared by the
  map and its inverse, tested on every original point.
- Inversion preserves admission; composition multiplies budgets.
  Invertible conjugation preserves admission in both directions and
  the original map is recovered exactly.
- Increasing a positive budget preserves admission for convex bodies
  containing the origin.
- The exact catalog matrix definition cannot admit a singular matrix:
  the lower containment forces the range to contain K, and the
  nonempty interior forces full range. This recovers an invertible
  linear map with the very same two inclusion witnesses.
- Every map admitted by K is admitted by its symmetric core
  C = K ∩ (−K): apply both directions to the two opposite original
  points. C remains compact, convex, symmetric, and contains the
  origin in its interior. Therefore the same lower integral with the
  same determinant density satisfies ρ(K,λ) ≤ ρ(C,λ).
- The original integral is monotone in the positive scale budget.

Sixteen theorem endpoints independently checked in Lean 4.33.1
at trust zero, single thread, exit 0, no warnings, using only
propext, Classical.choice and Quot.sound.
Source SHA-256
`bd6a11e749b3a64a607b3efea67706e0a04db8471c2d32455cecafdf7ca8c75b`;
log SHA-256
`5c2bf4c1eecfc4961fd0b611a61991748086180b0f92629ec9814199aa8380d7`.

## Complete planar comparison

The original proposition and all 9,396 lines of the catalog proof
were independently replayed with Lean 4.33.1, trust zero, single thread.
The statement's definitions were retained exactly. Its unproved theorem
was replaced by a transparent proposition, preserving the original
solution's type without importing a sorry. The proof body is unchanged.
The entire replay exited 0, no warnings, and the final theorem depends
only on propext, Classical.choice and Quot.sound.

The catalog argument compares both determinant signs. It disintegrates
the determinant-weighted measure using determinant scale and trace
coordinates, then compares elliptic and de Sitter fibers with the disk
fibers. The symmetric-core reduction attaches those comparisons to
all original pointed convex bodies, not just symmetric ones.

- [PlanarAlmostSymmetryReplay.lean](PlanarAlmostSymmetryReplay.lean):
  exact existing proof and original target, independently checked.
  The source is archived with [attribution](NOTICE-LEFT-TO-SOLVE.md)
  and [Apache-2.0 license](LICENSE-APACHE-2.0).
- [AlmostSymmetryJoin.lean](AlmostSymmetryJoin.lean): three independent
  endpoints verify definitional equality of the shell set and the
  determinant-weighted integral with the earlier source, and the
  original planar comparison in those same definitions.

All three local files were rebuilt at trust zero; the full replay
ran for approximately 650 seconds (single thread, cloud build).
The final three correspondence checks also exit 0 without warnings
and with standard axioms only.

| File | SHA-256 source | SHA-256 check log |
| --- | --- | --- |
| PlanarAlmostSymmetryReplay.lean | `06d2efa86f4bd94eb634ef3d85480eb24a6c8041dda54731f05f05dc7ec4d159` | `af941ee69dd7233461eab6de70b06fc5648471f014dc4ce4b1eb6f65ae9a5d5c` |
| AlmostSymmetryJoin.lean | `b63de37d2ebb6230e593d97a094b771c9b14974134be800a454a2d48fab610cf` | `e5022134d2d7545d4f13e91b897cefaa61521d6e1befacc5608ba4e2f81cda16` |

To reproduce, use Mathlib v4.33.1 on LEAN_PATH and Lean
`--trust=0 -j1 --root=.` from this directory. Build
`AlmostSymmetryShell.lean` and `PlanarAlmostSymmetryReplay.lean` with
`-o <module>.olean` before compiling `AlmostSymmetryJoin.lean`.
The complete Mathlib cache was available for the original import;
no local proof assumptions or external numerical certificates are used.

## Current boundary

Closed at the catalog and original Question 3 planar scope: the
determinant-weighted measure of almost-symmetries of every pointed
planar convex body is bounded above by that of the disk.
This is verification of an existing proof, not new authorship.
The other five questions and higher-dimensional generalization remain
distinct.

Next distinct problem:
[An affine characterization of ellipsoids?](https://mathoverflow.net/questions/286244).
Compare its original conditions with the pinned catalog proposition
before moving the structure.
