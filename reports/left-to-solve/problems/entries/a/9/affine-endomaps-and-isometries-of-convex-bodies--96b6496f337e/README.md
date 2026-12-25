# Affine endomaps and isometries of convex bodies

## Original question

When can an affine group action on a compact convex subset of a Hilbert
space be conjugated by an affine topological embedding to an action by
isometries on its image? The finite-group orbit construction is given
in the original question; the question asks how far the group or
carrier hypotheses can be weakened.

- [Original question](https://mathoverflow.net/questions/102080)
- [Catalog statement and evidence](https://lefttosolve.com/p/mo-102080)
- [Catalog statement](https://github.com/lefttosolve2/open-math-agents/blob/3211839da681b6e2eb741bb15065194e640d95f4/statements/mo-102080.lean)
- [Catalog proof, credited to @marcusbuffett](https://github.com/lefttosolve2/open-math-agents/blob/3211839da681b6e2eb741bb15065194e640d95f4/proofs/mo-102080.lean)

## Affine shape

**Move:** apply a group element to each point of the original compact
convex carrier. **Fixed:** original membership, coefficients of convex
combinations, and the labels of the full inverse orbit.

For a compact group with a continuous action, write the inverse orbit
as e(x)(k) = k⁻¹·x. The affine combination is carried at each k separately.
The identity coordinate recovers the original point before passage to
L²; continuous representatives are determined by their Haar-a.e. equality
because Haar measure has full support. Thus the L² representation also
retains the point. Acting by g replaces k with g⁻¹k; left Haar invariance
keeps the squared-distance integral unchanged. This is an invariant
metric on the represented carrier, not an assertion that its original
Hilbert metric is unchanged.

## Checked work

The catalog proposition gives a continuous injective convex-affine
embedding into L² for a compact Hausdorff second-countable topological
group acting continuously. It checks the compact-group suggestion in
the question, not the weakest possible hypothesis.

Independent Lean 4.33.1 replay at trust zero: proposition and proof body
unchanged; replaced the omnibus import with the six needed Mathlib
modules and gave the theorem a standalone name. Exit 0; only
`propext`, `Classical.choice`, `Quot.sound`. Two unused-binder
linter warnings are from the exact original proposition (not proof gaps).
Statement blob d5f2490329039829a6afb3571484ae43bc5cae0a; proof blob
48a0580ab8241319bab7d19470a78da52926c616.
Replay SHA-256 `2fb7f4ac56ac47f9b68c43c4cd2de57a694e61f01a624ccc9fc03c762862c70b`;
log SHA-256 `d1d19c694d1e27b83761e864fe955887b69ae683dbd061e499a20ec9b4f03ad1`.

The separate [uniformity check](ConvexActionUniformity.lean) establishes
a necessary condition for any continuous injective isometric realization
of an action on a compact metric carrier:

- A single δ > 0 must work for every group element, for each ε > 0:
  d(x,y) < δ implies d(g·x,g·y) < ε.
- If arbitrarily close original pairs can be separated by a fixed
  positive amount under some action element, no such realization exists,
  even without requiring the embedding to be affine.

The proof recovers the original points using the inverse of the
continuous embedding onto its compact image; both directions have
uniform continuity moduli. The same modulus works for all action
elements because encoded distances are preserved.

Both endpoints independently checked at trust zero, exit 0, no warnings,
standard axioms only. Source SHA-256
`d3ddad6d478b8cc8b49c18e5a1622a86c24fe56e6355b4ee9a3faa7ce92a8d7c`;
log SHA-256 `f49383cccdb73cff0754c80331e77034ee694d86c9f3be603d753c51500fa4f7`.

## Full action-level criterion

For a compact convex subset of a real Hilbert space and a group acting
by continuous affine self-homeomorphisms, the following are equivalent:

1. A continuous injective affine embedding into a real Hilbert space
   exists such that the transported group action preserves distance.
2. The original action maps are equicontinuous (equivalently, on this
   compact metric carrier, uniformly equicontinuous).

The necessary direction is the uniformity check above. For sufficiency,
do not require the original group itself to be compact. Work with its
actual image of continuous selfmaps under composition. Arzelà–Ascoli
makes the closure of the forward maps compact. Keep their inverse maps
as a second coordinate; the inverse equations are closed, so limits are
still invertible. The closure of the subgroup is compact in this paired
topology. Composition and inversion are continuous; the original action
maps into this closure as a homomorphism (its kernel can be nontrivial).
Every original point is acted on exactly as before. Convex-affine
equalities are closed under limits, so each limiting map retains the
same affine relation.

The verified compact-group Haar theorem now applies to this compact
closure. Restrict its action to the original group. The resulting L²
space is a complete real inner-product space. This supplies the actual
Hilbert-space realization and the reverse implication, without changing
the original carrier or identifying distinct original points.

**Checked endpoints:**

- [ConvexActionClosure.lean](ConvexActionClosure.lean): compact closure of
  the action family, compact closure of the units subgroup with forward
  and inverse coordinates, exact original action, two inverse recovery
  equations, and preservation of convex-affine combinations.
- [ConvexActionReplay.lean](ConvexActionReplay.lean): the previously
  verified catalog theorem, archived with attribution and its Apache-2.0
  license so the joined source can be reproduced.
- [ConvexActionJoin.lean](ConvexActionJoin.lean): existence of an actual
  complete real inner-product target, equivalence with uniform
  equicontinuity, and equivalence with equicontinuity on the compact
  carrier. The necessity source and the exact catalog replay are
  imported rather than re-proved.

All four files independently rebuilt in dependency order at Lean 4.33.1
trust zero, single thread. All exits 0; all printed axiom dependencies
are only `propext`, `Classical.choice`, `Quot.sound`. Replay retains
the original two unused-binder linter warnings; the three original
local files have no warnings. Rebuild from this directory with Mathlib
on the Lean search path: run Lean with `--trust=0 -j1 --root=.`,
using `-o <name>.olean <name>.lean` for Uniformity, Replay and Closure,
then Join. Put this directory on LEAN_PATH for Join.

| File | SHA-256 source | SHA-256 replay log |
| --- | --- | --- |
| ConvexActionUniformity.lean | `d3ddad6d478b8cc8b49c18e5a1622a86c24fe56e6355b4ee9a3faa7ce92a8d7c` | `f49383cccdb73cff0754c80331e77034ee694d86c9f3be603d753c51500fa4f7` |
| ConvexActionReplay.lean | `90508ed8c01142fc984faf39da7bcf9879e05d231a7ffa39cdec340a23d4ca79` | `d4ed911c6f9f4c7d946f1c4a6bedf3deee6829123ff12af4b72075e74409282f` |
| ConvexActionClosure.lean | `1b1d4cbcb2f10bcb2245bc882c8de6c5b3119c0e31ba1fb82fd09d5e39676063` | `3e94728fc35f057167721c5d80e1b0f3c058f1967800122e40a64400d7f2ed7a` |
| ConvexActionJoin.lean | `14b7d578104a661298c62704e7a17e6882a061844637681574bd0d2542bcf861` | `ed02636b338621ef5359f99b3051f7aec972ee1a55316e4e8f007e1b4761058a` |


## Finite-dimensional carrier condition

Every family of affine self-maps of a compact convex subset of a
finite-dimensional real normed space is uniformly equicontinuous.
The carrier may have empty ambient interior: its intrinsic interior
in its affine span provides a common relative ball of radius ρ > 0.
The empty carrier is handled separately.

Take c in that relative interior and an upper bound D ≥ 1 for all
distances between carrier points. For any c, x, y, w in the carrier
and t ≥ 0, the relation w = c + t(y − x) survives every affine
self-map f:

    f(w) − f(c) = t(f(y) − f(x)).

Indeed, (c + t y)/(1+t) = (w + t x)/(1+t) is one common convex
combination inside the original carrier, so applying f to either
description yields the relation. No extension of f outside the carrier
is needed. For ε > 0, choose t = (D+1)/ε and δ = ρ/t.
If d(x,y) < δ, the relative ball supplies w = c + t(y − x) inside
the carrier. Its image satisfies t d(f(x),f(y)) ≤ D < t ε.
The same δ works for every f. Neither individual continuity nor
a group is needed for this uniform-modulus argument.

[ConvexActionFiniteCarrier.lean](ConvexActionFiniteCarrier.lean)
verifies the exact scaled-displacement identity, the existence of the
relative ball, the common modulus, the finite-dimensional specialization,
and the original group-action conclusion via the checked action-level
criterion. In particular, every affine group action on a compact
convex subset of a finite-dimensional real Hilbert space has an
affine isometric Hilbert representation. No separate continuity
hypothesis on individual action maps is needed: the shared modulus
implies it.

Five endpoints checked at Lean 4.33.1 trust zero, single thread,
exit 0, no warnings; only standard axioms.
Source SHA-256 `7a578fad5dbf7011c712eee5e62da25f2cedf5788f75157489853eee017e4622`;
log SHA-256 `d6533772450de41539a3dc9ed4f0f81455ef321b7146e14c0c9a17867c1b4d54`.
Compile after the four earlier modules, retaining the same Mathlib
version and trust setting.

## Infinite-dimensional boundary: the compact Hilbert cube

In H = ℓ²(ℕ, ℝ), use the closed coordinate box

    B = {x ∈ H : 0 ≤ x_i ≤ 2^(-i) for every i}.

The product of unit intervals is compact. Multiplying the ith
normalized coordinate by 2^(-i) defines a continuous injective map
into H: the coordinate-vector series has summable norm bounds.
The image is exactly B, not merely a dense subset. Recover each
original normalized coordinate by division by its positive bound.
Thus B is compact and convex, with a homeomorphism to the product.

Let the group of permutations of ℕ act on the normalized coordinates
by inverse reindexing. On B the actual map has coordinate formula

    (g · x)_i = (2^(-i) / 2^(-g⁻¹(i))) x_{g⁻¹(i)}.

Every map is continuous on B and preserves every affine combination;
the inverse permutation recovers each original coordinate. The action
is an actual group action on the same carrier. No extension of an
arbitrary infinite permutation to the whole Hilbert space is asserted
or needed.

But the coordinate vertex v_n = 2^(-n)e_n approaches the origin. The
transposition of 0 and n sends v_n exactly to e_0 and fixes the origin.
Their post-action distance is one, independently of n. This violates
the common-modulus criterion. Even an arbitrary continuous injective
isometric realization into a metric space is impossible.

[ConvexActionHilbertCube.lean](ConvexActionHilbertCube.lean) verifies
the norm domination of the infinite series, exact coordinate recovery,
compactness and convexity of the original box, the group action and
continuous affine maps, exact vertex movement, and the separated-pairs
obstruction using the existing Uniformity module. Twenty endpoints
checked at Lean 4.33.1 trust zero, single thread, exit 0, no warnings;
only standard axioms.
Source SHA-256 `c02e9131296cdccd0b41b274247a24355fa6e59e3d293b2049c5f3ce0623e97e`;
log SHA-256 `c70a36485c907839956ef4af9738766fb21d6d093caa407d7ee3950575e152d1`.

## Current boundary

The exact given-action criterion, compact-group sufficiency,
finite-dimensional-carrier sufficiency, and failure of unrestricted
compact convexity in infinite dimension are checked. This answers the
original action-level existence and weakening questions. It is not a
classification of all infinite-dimensional carriers or abstract groups.
The compact cube is a counterexample to dropping the action condition
in general, not to the sufficiency of equicontinuity.

Proceed to the distinct original question
[An affine invariant of convex bodies](https://mathoverflow.net/questions/160754):
compare its original invariant with the pinned catalog proposition.
