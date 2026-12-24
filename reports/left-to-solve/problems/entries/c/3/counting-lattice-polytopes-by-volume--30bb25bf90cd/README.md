# Counting lattice polytopes by volume

## Original question

Count full-dimensional integer polytopes up to integral unimodular affine transformations with ordinary volume at most a bound B. The author asks about dimension increasing, the volume bound increasing, the normalized-volume version, and the relationship to the number of simplices in a triangulation.

- [Original question](https://mathoverflow.net/questions/394854/counting-lattice-polytopes-by-volume)
- [Catalog entry](https://lefttosolve.com/p/mo-394854)
- [Pinned Lean statement](https://github.com/lefttosolve2/open-math-agents/blob/3211839da681b6e2eb741bb15065194e640d95f4/statements/mo-394854.lean)
- [Pinned Lean proof](https://github.com/lefttosolve2/open-math-agents/blob/3211839da681b6e2eb741bb15065194e640d95f4/proofs/mo-394854.lean), credit in the source: seionwon

## Affine shape

Keep the complete lattice-point set of the polytope, not just a vertex list. A common map x ↦ Mx+t with integral matrix M, integral inverse N and integral translation t preserves integer addresses. The displacement becomes M(B−A); translation cancels. The absolute determinant of M is one. The real convex hull and the recovered lattice sites transport exactly, and normalized volume d!·vol(P) stays fixed. Count orbits of this relation, not the number of different coordinate presentations or merely the number of volume values.

## Current checkpoint

[VolumeAffineOrbit.lean](VolumeAffineOrbit.lean) checks 19 declarations in Lean 4.33.1 at trust level zero with only standard axioms:

- Forward and inverse integer coordinates recover the original lattice points. Casting the matrices and coordinates to the reals commutes with the move.
- Hull membership and saturation (all lattice points of the hull, no omissions) transport in both directions.
- Integral inverse matrices force unit absolute determinant. Lebesgue measure and its factorial normalization are invariant.
- Every integral affine equivalence of the catalog has such a matrix and inverse. The actual saturation and volume tests descend to the quotient: existence of an admitted representative is equivalent to the exact orbit gate.
- Integer simplex determinant mass is preserved; a determinant numerator and denominator in a barycentric ratio acquire the same determinant factor, so the ratio recovers its original value.

The new source SHA-256 is `02fd2c491524ea1d253b48e6b96ea2f771883b1049b971a24b8f409476286296`; check log SHA-256 `72c6c56f35e51b0ed9ad61cacd286b4d33724201bb1940d7a385a286170e7034`.

## The catalog's exact asymptotic scope

For each fixed positive integer v, write C(d,v) for the number of full-dimensional lattice-polytope orbits of normalized volume at most v, i.e. ordinary volume at most v/d!. The source proposition asserts finiteness and the limit

$$\lim_{d\to\infty}\frac{C(d,v)}{(d+1)^{v-1}}=\frac{L(v)}{(v!)^2},$$

where L(v) counts labeled commutative group laws on v labels. The proof separates full-volume-v simplices encoded by generating zero-sum character multisets modulo group isomorphism from the remaining polytopes marked by a simplex of smaller normalized volume. This is not the same as ordinary volume B held fixed while dimension grows, or a bound that grows with d.

The entire pinned 4,322-line catalog proof was independently replayed in Lean 4.33.1 with trust level zero, exit 0. The source proposition replaced the imported unproved declaration by an identical proposition; the proof bodies were unchanged. The final theorem depends only on propext, Classical.choice and Quot.sound. The 66 linter/deprecation warnings do not introduce axioms. This checks the stated fixed-v asymptotic, including its nonsimplex remainder, rather than assuming the character classification. Statement blob `6877ff2129e12b7b35b25bde4258d91d5cbb9be2`; proof blob `b808c8ce9ac81b992d98c98d60926c364ae131ca`; replay source SHA-256 `47b2aa7dd6424bcf32f958cab67009e9e0a7c49103972ffc68af24f169cf3abc`; log `1da95f2f3682d4da4698fb7c0bcf9e963036ce81a5387175b7e3f32fc0d330c7`. No external submission.

For fixed d ≥ 2 and increasing volume, the known order of growth of the logarithm of the number of orbits of exact attainable volume V is V^((d−1)/(d+1)), with dimension-dependent constants: [Bárány–Vershik 1992](https://www.renyi.hu/~barany/cikkek/52.pdf), upper bound; [Bárány–Yuan 2014](https://www.renyi.hu/~barany/cikkek/145.pdf), lower bound. The cumulative upper bound sums over at most floor(d!B) integer normalized volumes, and the lower bound uses the largest attainable level below B; this yields the same order for the logarithm of the cumulative count in fixed dimension. These are external mathematical results, not locally verified proof terms. They do not supply uniform estimates as dimension grows.

## Triangulation and exact normalized volume

[VolumeTriangulation.lean](VolumeTriangulation.lean) adds eleven Lean 4.33.1 trust-zero bridge checks. For each original integer simplex with vertices p₀,…,p_d, the signed displacement matrix has columns p_i−p₀. Applying the chart to the standard simplex recovers every original vertex and the exact real hull. Its normalized volume is the nonnegative integer determinant mass Δ = |det(p₁−p₀,…,p_d−p₀)|. A full-dimensional simplex has Δ ≥ 1.

The cover certificate consists of a finite family of full-dimensional lattice simplices, equality of their union with the original polytope P, and pairwise disjoint interiors. Two convex pieces with disjoint interiors may still share boundary points, so their intersection is contained in the union of their null frontiers. The proof establishes additive Haar measure disjointness, not false pointwise disjointness. Each simplex has finite measure. Thus if a triangulation has k maximal simplices, its normalized mass and count satisfy

$$d!\operatorname{vol}(P)=\sum_{i=1}^k\Delta_i,\qquad k\leq d!\operatorname{vol}(P).$$

Equality holds precisely when every full-dimensional cell has unit determinant (a unimodular triangulation). Normalized mass is invariant; the number of pieces is not generally invariant under a change of triangulation. For example the lattice segment [0,2] can be treated as one segment of determinant mass 2 or as [0,1] and [1,2], each of mass 1, if intermediate lattice sites are allowed. Both have total mass 2. This bound is not an enumeration of affine equivalence classes or a proof that a unimodular triangulation always exists.

The local bridge takes the rationally normalized standard-simplex volume as an explicit input. The joined replay plugs in the exact standard-simplex integration proof from the pinned catalog source (credited to seionwon), with unchanged proof bodies; six additional endpoint checks discharge that input, giving the actual simplex formula and the triangulation mass/count statements without it. Both the standalone bridge and the joined replay passed trust level zero and standard axioms only. The joined replay is retained separately, not copied as an upstream proof body into this repository.

New source SHA-256 `6c1fe784ebf5e74c2750a9747e925480d6b2e2f8d7746f8f6b28a7b0767ed125`; standalone log `bcbe1e42d1e6abcd332932026db27f9b90029b5926d5b3e4aacd1e0b1d16d989`. Joined replay source `3394832ac97ad30ed3228fbc9a53e3b08b836474ffb7b1be7d30446f3af9bcf7`; output `1bbe1ad7bad2e75e834dcc3337ae8c794343d3b9b8b84d4b4dd54476f168c1c2`. Seven harmless upstream linter warnings; no errors or extra axioms.

## Growing dimension with an ordinary volume cap

[VolumeDiagonalFamily.lean](VolumeDiagonalFamily.lean) constructs, in every positive dimension d, one simplex with vertices 0, k e₁, e₂,…,e_d for every positive integer k. Its original integer displacement matrix is diagonal with entries k,1,…,1; determinant mass equals k. The bounded coordinate box [0,k]^d contains the entire simplex. Filtering the integer box by exact hull membership recovers the complete lattice-point set, and the hull of that saturated set is exactly the original simplex.

The carried normalized volume is k and ordinary volume is k/d!. The prior quotient invariant forces unequal k to produce unequal affine-unimodular orbits. Thus for an ordinary cap B ≥ 0, the checked construction embeds every positive integer through floor(d!B) into the ordinary-volume orbit set. Its cardinality is at least

$$\lfloor d!B\rfloor.$$

For example at ordinary volume cap 1, there are at least d! distinct classes. This is a factorial-scale lower bound, not an assertion of matching growth or substitution of a growing cutoff into the fixed-v limit. The floor inequality is exact, and the earlier finite integer-cap theorem bounds the ordinary-volume set by the integer ceiling plus one. The normalized-volume formula consumes the separately checked standard simplex normalization. The joined replay discharges normalization and proves the actual injective family. The numerical cardinal bound uses finiteness of the integer-cap catalog (already verified).

Nineteen new checks passed at Lean 4.33.1 trust level zero without warnings; four joined endpoints passed using the exact normalization excerpt, with only standard axioms and seven harmless upstream warnings. Source SHA-256 `cd8d1fee79c7310861a3ac2eebe6bf1644ee925d2dd3a1487f36aabd00dd710b`; check log `4a0d7aa8b1a8092378298a1e4b80e10cdeaa61e2cdc2d0b1bed567f978abc84f`. Joined source `19bc2a7eed9587827dcca6f4af154d8e12af1ed9f6533728b94bf47181c6da98`; output `8491dfdfc550ab969748b66701769fb74b1a26d7e67668dfe95a3e4d4cda4ba6`.

This file imports the two preceding local proof files rather than redeclaring their invariants. From the repository root, on a POSIX terminal with the pinned Lean/mathlib environment:

```sh
dir="$PWD/reports/left-to-solve/problems/entries/c/3/counting-lattice-polytopes-by-volume--30bb25bf90cd"
out="$(mktemp -d)"
lake env lean --trust=0 -j1 --root="$dir" -o "$out/VolumeAffineOrbit.olean" "$dir/VolumeAffineOrbit.lean"
lake env lean --trust=0 -j1 --root="$dir" -o "$out/VolumeTriangulation.olean" "$dir/VolumeTriangulation.lean"
lake env sh -c 'export LEAN_PATH="$1:$LEAN_PATH"; lean --trust=0 -j1 --root="$2" "$2/VolumeDiagonalFamily.lean"' sh "$out" "$dir"
```

## A uniform finite upper count

The simplex anchor in the pinned proof is an actual lattice simplex contained in the original polytope. Write its determinant mass as q. For every original lattice point y, multiply its barycentric coordinates by q; the resulting integer vector c has sum q, and the parts beyond its facets obey

$$q+\sum_{c_i<0}(-c_i)\leq \lfloor d!\operatorname{vol}(P)\rfloor\leq v,\qquad \sum_i |c_i|\leq 2v.$$

Thus each numerator is in [−v,v]. Each extra vertex used to expand the anchor costs at least one normalized unit of volume. At most v extra entries suffice; padding by an anchor vertex is allowed, and the hull of the selected points recovers the original hull. The complete lattice-point set is then recovered by saturation, not by mistaking this padded list for all the points.

A nonzero profile across these v entries is an integer vector in [−v,v]^v. At most 2v² anchor coordinates have nonzero profiles. The underlying simplex supplies q possible character labels. For each label and nonzero profile, its multiplicity is an integer from 0 through 2v²; the all-zero profile is determined by the total retained character count. This gives the dimension-independent profile-class bound

$$H(q,v)=(2v^2+1)^{q(2v+1)^v}.$$

The pinned simplex-class theorem and its exact code bound give at most L(q)(d+2)^(q−1) anchor classes of normalized volume q. A class with an anchor of mass v is itself a mass-v simplex; the remaining classes have an anchor of mass 1 through v−1. Hence for every d≥1 and integer v≥1,

$$C(d,v)\leq L(v)(d+2)^{v-1}+\sum_{q=1}^{v-1} L(q)(d+2)^{q-1}H(q,v).$$

Taking L(q) ≤ q^(q²), the number of all labeled operation tables, gives the entirely explicit estimate

$$C(d,v)\leq K(v)(d+2)^{v-1},\qquad K(v)=v^{v^2}+\sum_{q=1}^{v-1}q^{q^2}H(q,v).$$

For the ordinary cap B≥0, use v=ceil(d!B)+1 in the same upper bound. Together with the checked diagonal family this gives
floor(d!B) ≤ N(d,B) ≤ K(v)(d+2)^(v−1), with the dimension and cap both explicit. The upper bound is deliberately coarse. It neither asserts a uniform leading asymptotic nor answers the sharp joint-growth question.

[VolumeUniformBound.lean](VolumeUniformBound.lean) checks the finite profile capacity, zero-profile recovery, split count, polynomial upper estimate, monotonicity in labeled law counts, and operation-table bound. The standalone bridge passed six trust-zero checks. The joined replay uses the unchanged pinned catalog source to discharge the geometric split and simplex-law inputs, recover the scaled integer coordinates and total negative mass of each original point, and bound the ordinary-volume quotient. Four joined endpoints passed; only the standard Lean axioms occur.

Standalone source SHA-256 `4bd5270e841f4522daeefd83c62e7638706d60d2699946f0a57c45434098158e`; log `95715587ac046d2b99b175f105a8afc36afbaf91465c98d362dee0fba37226f6`. Joined source `a7a480c0df4dda222a6045fd5b5a9c9d28629109ee4a156116e80cbec4fecbb9`; log `322216203a86a625831d5e2db9147033f041269b7bda05cba83168f9d09092a0`. The exact joining declarations are in [VolumeUpperEndpoints.txt](VolumeUpperEndpoints.txt). To reproduce, append the standalone file without its first import line and then the endpoint text to the previously replayed catalog source described above, and run `lake env lean --trust=0 -j1 VolumeUniformJoinedReplay.lean`. The upstream proof body is not duplicated here.

## Remaining scope

The fixed-normalized-cap limit, exact triangulation mass, and uniform finite bounds for ordinary caps have now been checked. Fixed-dimension volume growth is cited from the literature, not replayed. Sharp joint growth as d and B vary remains separate. Next: [When do compatible affine maps glue?](https://mathoverflow.net/questions/344759/necessary-and-sufficient-conditions-for-affine-maps-to-coincide-on-their-respect). Compare the original question with the formal criterion: do overlap relations generate every relation among the labeled homogeneous points?
