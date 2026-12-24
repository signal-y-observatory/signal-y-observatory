# Covering all but k points with affine subspaces

## Original question

For 0 ≤ d ≤ n and 0 ≤ k ≤ 2ⁿ, determine the minimum number of codimension-d affine subspaces needed to cover exactly 2ⁿ−k points of the binary affine space F₂ⁿ, and determine which k are attainable. The question asks about general d and k and identifies the hyperplane and one-omitted-point cases as known special cases.

- [Original question](https://mathoverflow.net/questions/118135/covering-all-but-k-points-with-affine-subspaces) (Seva)
- [Catalog entry](https://lefttosolve.com/p/mo-118135)
- [Pinned statement](https://github.com/lefttosolve2/open-math-agents/blob/3211839da681b6e2eb741bb15065194e640d95f4/statements/mo-118135.lean)
- [Pinned proof](https://github.com/lefttosolve2/open-math-agents/blob/3211839da681b6e2eb741bb15065194e640d95f4/proofs/mo-118135.lean), credited to jaredwilder

The catalog uses distinct nonempty flats of direction dimension n−d, includes the empty family, and gives a finite inclusion-exclusion formula for each possible cover size m. This is an exact, potentially expensive criterion from which a least feasible m and the possible k may be recovered; it is not a closed-form growth law.

## Affine shape

Pin an actual omitted subset B, not only its size k. Let F be the entire finite family of codimension-d flats. Each permitted move adds an F-member that is disjoint from B. The omitted set decreases, but B cannot be crossed. An admissible final family H has omitted(H) = B, not merely B contained in omitted(H).

An affine automorphism carries every actual flat to a nonempty flat of the same direction dimension. Moving the family and B together carries membership and exact omissions through the same bijection and preserves the number of flats and omitted points.

## Catalog replay and exact count

Let avoid(D) be the set of all original flats avoiding D. The catalog counts families of exactly m distinct flats whose omitted set equals B by

$$N_m(B)=\sum_{C\subseteq V\setminus B}(-1)^{|C|}\binom{|\operatorname{avoid}(B\cup C)|}{m}.$$

For a particular family H, the alternating point-subset sum is 1 exactly when omitted(H)=B and 0 otherwise. Thus N_m(B)>0 certifies an actual cover of V\B using exactly m flats, and an admissible k is one for which such a B of cardinality k exists. This accounts for the original complement, not a cover of a smaller set or a family with repeated flats.

Pinned statement blob 1c1f56fe042964d117482f6576322db671efbb7b; proof blob 8eb343a16a7bc228fd8b767225fb300f318480d2. Independently replayed the original proof body in Lean 4.33.1 at trust zero, replacing the imported placeholder by the identical original proposition. Both the main equivalence and exact count lemma passed, standard axioms only, no warnings. Replay SHA-256 ee5d4f22e21faa5389bc712bdc6b528ea5abccf50d6f4acde1333d8e7ca00c7a; log 4e7baf16122ce9dbe35e96b3fcb57fd0c1e491440fd36d548be650687296212a.

## Recover the exact omitted set first

For a fixed B, a cover omitting exactly B exists if and only if **every point outside B belongs to at least one actual flat disjoint from B**:

$$\forall x\in V\setminus B,\ \exists S\in F:\ x\in S\ \land\ S\cap B=\varnothing.$$

Equivalently, the union of the full avoiding family is exactly V\B. This decides attainability for a given B without searching over covering families: all allowable flats are tested once for that omitted set. It does not in itself determine the minimum-size subfamily.

If one cover H of V\B with |H|=m exists, then every t with m≤t≤|avoid(B)| is possible: extend H inside the avoiding family by exactly t−m new flats. The complement decreases but never crosses B, and all points outside B were already covered. The feasible sizes for a fixed attainable B form the full integer interval from the minimum to the size of the avoiding family.

The checked affine transport establishes the same fixed-size cover gate after any invertible affine coordinate change, carrying each original flat and the exact B. It preserves dimension, membership and the number of flats. Equal cardinalities of two unrelated omitted subsets alone do not prove that their minimum covers agree.

[AffineCover.lean](AffineCover.lean) verifies thirteen declarations at trust zero without warnings: the omission/avoidance equivalence, exact pointwise attainability, maximal avoiding family, feasible-size interval, exact affine movement and cover correspondence. Source SHA-256 fba76ed5d6541c833d9a1e45cd7cd2d3b9991231e4f913117d30c7d5ea0a61c7; log 133e4ab4a08b2c1a771c44476c5603add57dd5551cd2a5a802d8e7d29f4d11d1.

The joined replay verifies that the new flat family and omission operation are definitionally identical to the pinned catalog definitions, connects catalog count positivity to the exact fixed-B cover, and proves the pointwise and affine-transport gates for catalog feasibility. Five additional endpoints passed with only standard axioms and no warnings. Joined source SHA-256 335f3202eaf41290fb0b6ecb54d07e4fb70e85629750708eddf5ad54b377ce0a; log b691aa462a3d14a5bf5e8844c7009ac43c7c6e817d92df951c308a5f2807a973. No external submission.

## Binary affine lines: exact minimum

Let n≥1 and d=n−1. Each actual nonempty direction-rank-one flat has exactly two points, since translation from any member identifies it bijectively with its direction and the scalar field has two elements. Conversely every distinct pair is its own affine line: the two coefficients 0 and 1 recover exactly the two endpoints. Thus the original flat family is the complete unordered-pair family, not a sampled graph.

For a pinned B with k points, write p=2ⁿ−k. A cover exists exactly when p≠1. If p=0 the empty family works; otherwise p≥2 and every point can be paired with another point outside B. No line can cover a singleton without crossing B.

The minimum number of lines is

$$m_{\min}=\left\lceil\frac{2^n-k}{2}\right\rceil$$

for every attainable k. Each line contributes at most two points. Pair off disjoint endpoints until nothing is left, or cover the last three points by two lines sharing one endpoint. This attains the lower bound with actual distinct lines and exact original omission. All k in 0≤k≤2ⁿ are attainable except k=2ⁿ−1. The result therefore depends only on k for this particular family, not the arrangement of B.

[AffineCoverLines.lean](AffineCoverLines.lean) verifies eleven declarations, including exact flat cardinality in every direction rank, binary pair/line correspondence, constructive minimum, fixed-B and global attainable-k and minimum formulas. Lean 4.33.1, trust zero, exit 0, no warnings, only propext, Classical.choice, Quot.sound. The unchanged AffineCover dependency was rebuilt at trust zero; for independent replay compile AffineCover.lean to AffineCover.olean in an isolated directory, add that directory to LEAN_PATH and check AffineCoverLines.lean with the same mathlib environment. Source SHA-256 852f99c0cd1c16c7af5ade46e914efe2c5d601f428f8a004117ef37d60338f0e; log da5bc5ebe920802a3cbb894ab01ceb3852a80acda90b65f84100546433d39c6f.

## Rank zero: exact recovery and uniqueness

When d=n, direction rank is zero. A nonempty flat has one point, and every singleton is an actual flat. For each pinned omitted subset B the covering family is forced: precisely the singleton of each point outside B. Thus every k between 0 and 2ⁿ is attainable, including the empty cover when k=2ⁿ. Every valid cover has exactly 2ⁿ−k members. This is stronger than a least-size formula: the family is unique for the original B.

## General flat capacity

Set q=2^(n−d), the actual cardinality of every nonempty codimension-d flat, and p=2ⁿ−k. For an exact cover of m distinct flats, p≤mq, because each flat contributes at most q different points. A nonempty complement must contain at least one complete flat, so 0<p<q is impossible. When p=q, an exact cover exists if and only if the complement itself is an actual rank-(n−d) affine flat. Cardinality alone does not certify its geometry.

[AffineCoverRankZero.lean](AffineCoverRankZero.lean) verifies eleven declarations at trust zero, no warnings and only standard axioms. The unchanged AffineCoverLines dependency was rebuilt at trust zero before the new check. For replay compile both previous sources to oleans and then check the rank-zero source with the same LEAN_PATH and mathlib environment. Source SHA-256 739cb327ed7788e7b3f0df640894c9a1dde9ba830fc72896f5165b3b49ceba06; log 9cff27c71085a4999d1d36ef1333efaa41a86e9f4e36a27256acf5a1412f963a.

## Exact affine shape: displacement closure

The complete binary flat family is recovered by two conditions on the candidate subset S:

- Its cardinality is 2^(n−d).
- Whenever a, b and c are in S, the transported point a−b+c also lies in S.

The displacement a−b stays fixed when moved to c. Over F₂ the scalar is either 0 or 1, so this closure is exactly the affine-subspace axiom. The cardinality is positive and fixes the direction rank through the bijection from a chosen anchor to the direction subspace. The criterion works in every rank and is an equivalence, not merely a necessary test.

In F₂³ compare two sets, each with four points:

- Plane: {0, e₀, e₁, e₀+e₁}.
- Affine basis: {0, e₀, e₁, e₂}.

The plane contains every transported point, including e₀−0+e₁. The basis lacks that very corner. Both have complementary omitted sets of cardinality four, but since the flat capacity is four, only the first complement can be covered by rank-two flats. The second cannot be covered by any number of rank-two flats without crossing the omission. This separates geometry from count using an actual failed displacement witness.

[AffineCoverRankTwo.lean](AffineCoverRankTwo.lean) verifies twelve declarations, including the general exact closure/cardinality criterion, the two original four-point shapes, their identical omitted counts and opposite feasibility conclusions. Lean 4.33.1, trust zero, exit 0, no warnings, only standard axioms. The three original dependency sources were rebuilt in the same isolated mathlib environment before checking this source. SHA-256 6169198add75b769a7653a1bb0cb349e9614fe7534275f5c310f5dc932c541e2; log 3ab433bd74ba9ca9d12cf84b88f78a3c571f7dd9f9062080476d1dc9be40d4a4.

## Hyperplanes: the omitted flat determines the minimum

For n≥1, every actual binary affine hyperplane is one level f(x)=b of a surjective linear functional f. Its complement is precisely the other level f(x)=b+1. Thus omitting a nonempty B by a family of hyperplanes fixes the values of all the corresponding functionals at one anchor a∈B. In joint coordinates F, the original B is exactly a+ker F. If there are m hyperplanes, rank(F)≤m, and the codimension of B is rank(F).

Conversely, for a nonempty flat B of codimension r, quotient its actual direction and select r independent linear coordinates. The complementary levels of those coordinates form a cover with exact omission B. The rank lower bound forces the minimum to be exactly r, even when the original family has redundant equations.

In the notation of the question (covering flats of codimension d=1), the attainable omitted counts are k=0 and k=2^s with 0≤s≤n. For k=2^s the minimum is n−s hyperplanes; for k=0 it is two complementary parallel hyperplanes. In particular k=2ⁿ uses the empty family. At a fixed nonempty B, attainability requires that B itself be an actual affine flat, not merely that its cardinality be a power of two.

[AffineCoverHyperplanes.lean](AffineCoverHyperplanes.lean) verifies nineteen declarations at trust zero: exact quotient chart and kernel recovery, actual hyperplane/level correspondence, partner complement, codimension lower bound, coordinate construction, nonempty fixed-B minimum and feasibility, empty-omission minimum, all attainable counts and their minima. Lean 4.33.1, exit 0, no warnings, only standard axioms; all four earlier dependencies rebuilt under trust zero. Source SHA-256 3077586ea1455b5833bdd34334f24b57566b5c9148c965a3bc79e9ba3874f5d1; log 3eb19df0f8b39dc785e295daf9c32cf709c5851bc63449a2f9b5372153d22fde.

## Scope and next checkpoint

The original general problem now has an independently checked exact finite criterion plus the affine shape and capacity gates and explicit formulas at direction rank zero, direction rank one, and codimension one. The general higher-rank closed-form minimum is not claimed. Retain this distinction and move to the next distinct affine problem in the inventory rather than repeating the same cover checks.
