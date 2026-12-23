# Ben Green's Open Problem 50

## Original question

Let A be a nonempty subset of F₂ⁿ of density α. Does its tenfold sumset 10A contain a translate of a subspace of codimension at most C log₂(1/α), for a single absolute constant C?

[Original source](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#section.6) · [Catalog](https://lefttosolve.com/p/Green50.green_50) · [Pinned Lean statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/GreensOpenProblems/50.lean#L54)

The ten summands may repeat. The polynomial Bogolyubov question is distinct from polynomial Freiman–Ruzsa; the source notes that the latter does not settle this problem.

## Affine shape

A flat is v + W, where W is its direction subspace. The anchor v may move; codimension and the directions of W are preserved by invertible affine coordinate changes. Over F₂ a pair of points in this flat has sum equal to its difference in W, because v + v = 0.

## Current checkpoint

[Green50DenseFlat.lean](Green50DenseFlat.lean) proves that if B comprises more than half of the points of W, and v + B is contained in 5A, every r in W has two witnessed points of v + B summing to r. For each r, B and r + B must intersect by the cardinality bound. The original two endpoints are retained, so r belongs to 10A. The entire W is recovered, not merely a projected image. Lean also checks that when A itself has density greater than one half, 2A already fills the ambient space.

Six declarations passed Lean 4.33.1 at trust level zero with only standard axioms. These are sufficient conditions, not a proof of the unrestricted logarithmic codimension bound.

## Quotient recovery and codimension

A December 2, 2026 [preprint by Hosseini, Kelley and Lovett](https://arxiv.org/abs/2612.03344) reports a subspace in 8A of codimension O(log²(2/α)). It also gives a barrier to obtaining linear logarithmic codimension through its formulation of almost periodicity with a fixed number of convolutions. These are cited results, not independently formalized here.

[Green50QuotientLift.lean](Green50QuotientLift.lean) uses the remaining two summands directly. If W ⊆ 8A and q is the quotient by W, any witnessed point q(x) in 2q(A) recovers x in 10A: choose b,c in A with q(b+c)=q(x), then x−(b+c) lies in W. A flat in 2q(A) lifts with exactly its quotient codimension. If q(A) occupies more than half of a quotient fiber, the dense-fiber calculation recovers the entire lifted direction. If it occupies more than half of the whole quotient, 10A is the whole space.

Six additional declarations checked at trust level zero with standard axioms. The squared-logarithmic input and checked lift do not on their own force a flat of logarithmic codimension.

## Obstruction to an arbitrary quotient choice

[Green50HammingObstruction.lean](Green50HammingObstruction.lean) checks that the doubled binary Hamming ball of radius r is exactly the ball of radius 2r. Every affine flat in it has codimension at least n−2r: choose a point of maximal support in the flat. Restricting a direction to that support is injective, since a nonzero direction invisible there would enlarge the support.

For n=2m⁴, r=m⁴−m³ (m≥2), let t=m⁴, s=m³, and β be the density of the ball. Its density follows from binomial counting and the ratio

    binom(2t,t−s) / binom(2t,t) = ∏(j=0,…,s−1) (t−j)/(t+j+1).

The ratio is at least ((t−s)/(t+s))^s and at most exp(−s²/(t+s)), by bounding each factor with exp(−(2j+1)/(t+s)). The central coefficient is at least 2ⁿ/(n+1) and the tail has at most t+1 terms, each at most its last. Thus log(1/β)=Θ(m²), n=Θ(log²(1/β)), and doubled-ball flats have codimension ≥2m³. These binomial scale comparisons are ordinary mathematical estimates; Lean checks the support, exact doubling and dimension statements.

For exact binomial counts:

| m | n | r | log₂(1/β), approx. | Minimum codimension in 2B |
|---:|---:|---:|---:|---:|
| 2 | 32 | 8 | 8.16 | 16 |
| 4 | 512 | 192 | 26.82 | 128 |
| 8 | 8192 | 3584 | 97.23 | 1024 |

This is not a counterexample to Green 50. Lean also checks that 4B fills the whole space when 4r≥n. The example shows that an arbitrary quotient and its density alone do not establish a logarithmic-codimension doubled flat.

## Select the actual period kernel

[Green50PeriodKernel.lean](Green50PeriodKernel.lean) selects the full translation-invariance subspace of a set S, the directions w for which x belongs to S exactly when x+w does. These kernels nest under further addition. For W the period space of 8A, W is contained in 8A, every quotient fiber meeting 10A is complete, and

    x ∈ 10A  iff  q(x) ∈ 10q(A),   q : F₂ⁿ → F₂ⁿ/W.

This is an exact reduction, not just membership of a smaller subset. When the full period space of a sumset is quotiented out, its residual image has no nonzero period. In the Hamming example where 8A already fills the ambient space, this selection gives the whole space as kernel and leaves no spurious residual obstruction.

Eleven declarations passed Lean 4.33.1 at trust level zero with standard axioms.

## Density of the aperiodic residual

Choose W to be the full period space of 10A, let q be its quotient map, and write Q=F₂ⁿ/W and B=q(A). [Green50ResidualDensity.lean](Green50ResidualDensity.lean) checks that the original density α is at most |B|/|Q|. Each fiber injects into W by taking its difference from one original point; the exact cardinal product is |F₂ⁿ|=|W||Q|. The tenfold quotient sumset is aperiodic.

The aperiodic form of [Kneser's addition theorem](https://arxiv.org/abs/1303.3539), iterated through the partial sumsets, gives 10|B| ≤ |Q|+9. The kernel of any earlier partial sumset would also be a period of the final one. Lean checks the consequences of this numerical inequality as an explicit input:

    (10α−1)|Q| ≤ 9.

In particular, α≥1/5 gives |Q|≤9, and therefore dim Q≤3. The checked period space W is contained in the original 10A and has codimension at most three in this density range, conditional on the stated Kneser inequality. Kneser's theorem is cited, not independently formalized. For α≤1/10 this bound gives no upper bound on |Q|; this is precisely the quantitative gap rather than a missing membership witness.

Eight further declarations passed Lean 4.33.1 at trust level zero with standard axioms. The finite induction from the nine one-step growth inequalities, exact quotient density, and lifted subspace are checked.

## Recover a dense local affine slice

[Green50LocalSlice.lean](Green50LocalSlice.lean) fixes an injective linear coordinate map e : F₂ᵐ → F₂ⁿ and an anchor v. Every local source point b in B has its original witness v + e(b) in A. Pairing two witnesses cancels v, so every even sum in B maps into the same even sumset of A; in particular e(10B) is contained in 10A.

When B occupies at least one fifth of its local carrier, the checked conditional Kneser bound gives a local direction U of codimension at most three. Mapping U back into the original ambient space gives

    codim(e(U)) = (n−m) + codim(U) ≤ n−m+3.

The absolute mass of B also controls the dimension of its carrier. If |B| ≥ 2ⁿ/2ᵏ, then |B| ≤ 2ᵐ implies n−m ≤ k. Under the stated local Kneser inequality the actual recovered subspace in 10A consequently has codimension at most k+3.

Seven declarations passed Lean 4.33.1 at trust level zero with standard axioms. For example, a locally dense slice retaining a fixed positive fraction of A gives a logarithmic codimension bound up to an additive constant. This is a sufficient branch, not an assertion that every A has such a slice.

## A dense local slice is not necessary

Return to the same Hamming family of radius r=t⁴−t³ in n=2t⁴ dimensions. [Green50SliceObstruction.lean](Green50SliceObstruction.lean) checks that every injectively parametrized m-dimensional affine flat has an information set of exactly m distinct ambient coordinates. Their readings determine all local points even after translating the anchor. Restriction cannot increase Hamming weight, so the number of points of the flat in the original ball is at most the size of the m-dimensional ball of the same radius r.

For a uniformly chosen m-bit vector, its weight Z has mean m/2 and variance m/4, by summing independent Bernoulli coordinates. Thus the exact counting estimate, for 2r<m, is

    |ball_m(r)| (m−2r)² ≤ m · 2ᵐ.

This follows by summing (2Z−m)² over the cube and retaining only points of weight ≤r. The binomial second-moment estimate is supplied here as ordinary mathematics; Lean checks the projection, cardinal comparison, and subsequent inequality.

If t≥4 and the slice loses at most t³ dimensions, write m=2t⁴−c with c≤t³. Then m−2r≥t³ and 5m≤10t⁴<t⁶. Lean checks these comparisons and, with the stated counting estimate, proves that no such slice is one-fifth dense. Since log₂(1/α)=Θ(t²) for this family, any fixed logarithmic codimension allowance eventually lies inside that excluded range.

Six declarations passed Lean 4.33.1 at trust level zero with standard axioms. This rules out a universal dense-source-slice strategy, not Green 50: the earlier checked Hamming calculation gives 4A equal to the whole space for this family, hence 10A is also the whole space.

## Remaining obstruction

The original small-density problem must allow direct sumset expansion even when there is no dense source slice of logarithmic codimension. Exact quotient and local transport witnesses have been checked, but the unrestricted logarithmic bound remains open. The problem is retained at this boundary rather than treating a failed sufficient condition as a counterexample.

[Related affine shapes](../../../../../affine-audit/SHAPE-NOTES.md). Nothing submitted to Left to Solve.
