# Why does the large spectrum contradict a dense cap set with no strong increments?

## Original question

A cap set in F_3^n has no full affine line. Its large spectrum is a set of nonzero Fourier frequencies, not a set of points of the cap. The [MathOverflow question](https://mathoverflow.net/questions/201269) asks for the intuition behind Section 8 of [Bateman and Katz](https://arxiv.org/pdf/1101.5851#page=31): why does the arrangement of large frequencies contradict the hypothesis that a dense cap set has no unusually dense affine slices?

## Affine shape

[Finite affine configurations](../../../../../finite-affine-configurations/README.md). Keep the two spaces separate. In frequency space, Theorem 7.1 gives a small-dimensional subspace H and pairwise disjoint translated **pieces** lambda + H_lambda of the large spectrum, with H_lambda contained in H. It bounds the number of offsets lambda in any low-dimensional subspace. It does not assert that the entire cosets lambda + H are pairwise disjoint or that the offsets are sampled independently.

In point space, use the fibers A intersected with v + H-perp, where H-perp is the annihilator of H. The move is to split by affine fiber without losing the Fourier information carried by the translates of H.

## Current checkpoint

The [catalog theorem](https://lefttosolve.com/p/mo-201269) and its [Lean proof](https://github.com/lefttosolve2/open-math-agents/pull/288816/files) give global Plancherel and a cardinality upper bound for frequencies above the threshold, including zero if it qualifies. They apply to any nonempty set and positive threshold parameter. They do not use line-freeness or the no-strong-increments condition, prove existence of the translated pieces, or establish the contradiction. This is a source comparison, not an independent replay.

The intuition from Sections 7 and 8 is that the translated pieces place substantial Fourier energy in many organized frequency directions. In the original space, no strong increments keeps the affine fibers from being unusually dense. After discarding unusually sparse fibers, the paper transfers the frequency information to Fourier energy within the remaining fibers. This forces many spans of selected offsets to share more Fourier mass than is possible under the offsets' low-dimensional sparsity and the per-frequency bound. The contradiction compares these two estimates, not just the number of large coefficients.

## Next checkpoint

Formalize the first transfer in Proposition 8.2: the energy on the nonzero frequencies of H is a normalized sum of squared deviations of the sizes of the H-perp fibers from their mean. This is a local identity, not the Section 8 contradiction.

Nothing submitted to Left to Solve.
