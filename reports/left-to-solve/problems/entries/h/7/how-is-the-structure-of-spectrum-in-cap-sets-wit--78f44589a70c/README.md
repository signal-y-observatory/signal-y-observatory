# Why does the large spectrum contradict a dense cap set with no strong increments?

## Original question

A cap set in F_3^n has no full affine line. Its large spectrum is a set of nonzero Fourier frequencies, not a set of points of the cap. The [MathOverflow question](https://mathoverflow.net/questions/201269) asks for the intuition behind Section 8 of [Bateman and Katz](https://arxiv.org/pdf/1101.5851#page=31): why does the arrangement of large frequencies contradict the hypothesis that a dense cap set has no unusually dense affine slices?

## Affine shape

[Finite affine configurations](../../../../../finite-affine-configurations/README.md). Keep the two spaces separate. In frequency space, Theorem 7.1 gives a small-dimensional subspace H and pairwise disjoint translated **pieces** lambda + H_lambda of the large spectrum, with H_lambda contained in H. It bounds the number of offsets lambda in any low-dimensional subspace. It does not assert that the entire cosets lambda + H are pairwise disjoint or that the offsets are sampled independently.

In point space, use the fibers A intersected with v + H-perp, where H-perp is the annihilator of H. The move is to split by affine fiber without losing the Fourier information carried by the translates of H.

## Current checkpoint

The [catalog theorem](https://lefttosolve.com/p/mo-201269) and its [Lean proof](https://github.com/lefttosolve2/open-math-agents/pull/288816/files) give global Plancherel and a cardinality upper bound for frequencies above the threshold, including zero if it qualifies. They apply to any nonempty set and positive threshold parameter. They do not use line-freeness or the no-strong-increments condition, prove existence of the translated pieces, or establish the contradiction. This is a source comparison, not an independent replay.

The intuition from Sections 7 and 8 is that the translated pieces place substantial Fourier energy in many organized frequency directions. In the original space, no strong increments keeps the affine fibers from being unusually dense. After discarding unusually sparse fibers, the paper transfers the frequency information to Fourier energy within the remaining fibers. This forces many spans of selected offsets to share more Fourier mass than is possible under the offsets' low-dimensional sparsity and the per-frequency bound. The contradiction compares these two estimates, not just the number of large coefficients.

[AffineFiberEnergy.lean](AffineFiberEnergy.lean) proves the quotient form of Proposition 8.2. For an ambient finite abelian group X and subgroup K, let Q = X/K, and let n_v count points of A above v. The total squared Fourier norm of the nontrivial characters pulled back from Q, with ambient normalization, is

    (|Q| / |X|^2) * sum_v (n_v - |A|/|Q|)^2.

When X is ternary and K is H-perp, the characters of Q label those frequencies in H. The file checks that two points are in the same quotient fiber exactly when their difference is in K. The identity uses neither line-freeness nor a density-increment bound. Lean 4.33.1 checked it at trust level zero with only propext, Classical.choice, and Quot.sound. The file does not yet check the nested decomposition or the contradiction.

[NestedFiberVariance.lean](NestedFiberVariance.lean) checks the split in a product chart U x V. Each coarse label u indexes a row of fine labels v. The total squared deviation is the sum of the squared row-mean deviations weighted by |V| and the squared deviations within the rows. The mixed term vanishes because each row's deviations from its own mean sum to zero. Using the previously checked energy identity, the file also checks the Fourier normalization: total energy equals coarse energy plus the average of the locally normalized slice energies. This is the coordinate form of Proposition 8.3.
Lean 4.33.1 checked the declarations at trust level zero with only standard Lean axioms. This does not prove the density contradiction.

[SparseFiberBound.lean](SparseFiberBound.lean) checks the finite estimate used when discarding unusually sparse slices in Section 8. For M slices of mean mu, if every size is at most mu + a and k sizes are at most mu - b, then k*(a+b) <= M*a. For nonnegative mu and b and positive a+b, the discarded mass is at most a/(a+b) of the total. The bound uses the fixed total and the upper bound; it makes no claim yet about which frequencies survive the removal. Lean 4.33.1 checked it at trust level zero.

[FourierRemoval.lean](FourierRemoval.lean) checks the next transfer. If B is what remains of A, the Fourier difference is the transform of A minus B as a set difference. With the same ambient normalization, the sum of squared coefficient changes is exactly the density of the removed points. At threshold t > 0, at most removed density / t^2 coefficients change by at least t. Outside that set, a coefficient of magnitude at least s + t remains above s. This does not yet show how many of the original translated frequency pieces retain enough coefficients. Lean 4.33.1 checked the result at trust level zero.

[DisjointSpectrumPieces.lean](DisjointSpectrumPieces.lean) applies the budget to the disjoint translated pieces, not their whole cosets. If every piece has at least m coefficients and D is the set of coefficients that changed by at least t, then m times the number of pieces with at least half their coefficients in D is at most 2 times the size of D. Disjointness is what lets each affected coefficient be counted once. Every other piece keeps more than half its coefficients above s if they all started at or above s + t. Lean 4.33.1 checked both conclusions and the resulting Fourier bound at trust level zero. This does not yet give an upper bound on Fourier coefficients inside individual retained point fibers.

[TernarySliceFourier.lean](TernarySliceFourier.lean) checks the finite estimate behind [equation (8.1)](https://arxiv.org/pdf/1101.5851#page=34). The three residue counts add to the size of the retained point fiber. A nontrivial cube root of unity gives three phases that add to zero, so subtracting a common upper count U leaves the coefficient unchanged. The three deficits are nonnegative and total 3U minus the fiber size. With ambient normalization N, this bounds the coefficient by (3U - fiber size)/N. In particular a per-slice cap of mu + a and a total at least 3mu - b give (3a + b)/N. Lean 4.33.1 checked the count, regrouping, and bounds at trust level zero. The hypotheses in the paper must still supply those caps at the claimed scale.

[SpanFiberEnergy.lean](SpanFiberEnergy.lean) keeps a chosen set of fine-frequency labels instead of summing over the whole dual space. For each label, Parseval in the coarse coordinate makes the global energy above that label equal to the average local energy, using global normalization D and local normalization D/|U| for U coarse labels. If m distinct global coefficients above the chosen nonzero labels have magnitude at least s, the average local energy on those labels is at least m*s^2. Lean 4.33.1 checked this in a product chart at trust level zero. The average includes empty fibers with zero contribution; it does not imply that every retained fiber has large energy.

[FiberEnergyCount.lean](FiberEnergyCount.lean) checks the counting step. For M fibers with average energy at least a, and each energy at most C, at least M*(a-t)/(C-t) fibers reach threshold t when t < C. A fiber below t contributes at most t; a fiber at or above t can contribute at most C. The spectral version takes a = m*s^2 from the preceding proof and keeps only the chosen nonzero frequency labels. Lean 4.33.1 checked the bound at trust level zero. It takes the per-fiber cap as an input; this step does not establish the dimension-dependent cap used in the paper.

[SpanOverlapEnergy.lean](SpanOverlapEnergy.lean) checks the weighted overlap step. A frequency appearing in k selected spans contributes its weight to k^2 ordered pairs, including self-pairs. If each of m spans carries mass at least q and the total ambient mass is W > 0, weighted Cauchy-Schwarz gives summed overlap at least (m*q)^2/W. Removing the self-pairs subtracts exactly the sum of the individual span masses. The frequency set can exclude zero. Lean 4.33.1 checked these bounds at trust level zero; they do not yet give the opposing upper bound on randomly chosen spans.

[SpanIntersectionRank.lean](SpanIntersectionRank.lean) checks the geometric part of the upper bound. The dimension of the intersection is at most k, the combined number of generator occurrences minus the dimension of their joined span. The bound counts repeated generators as separate occurrences rather than silently deleting them. Over F_3 this leaves at most 3^k - 1 shared nonzero frequencies. Lean 4.33.1 checked the dimension and counting bounds at trust level zero. This is a deterministic bound for one pair; it does not control how often large k occurs.

[SpanRankStep.lean](SpanRankStep.lean) checks both branches of a single draw. An offset already in the current span leaves rank unchanged and adds one to the deficiency. An offset outside it increases rank by one and leaves the deficiency unchanged. If the sparsity hypothesis permits at most C offsets inside a span of the current dimension, then at most C unused offsets can leave rank unchanged. A uniform draw from M remaining offsets therefore has a stall fraction at most C/M. Lean 4.33.1 checked the rank updates and the finite ratio at trust level zero. The cap is a hypothesis, and the bound is conditional on the already chosen prefix.

## Next checkpoint

Combine the conditional one-step bounds to control the expected value of 3^k for the final deficiency k. This uses a bound at each prefix, not independent draws, and connects directly to the upper bound 3^k - 1 on nonzero intersections.

Nothing submitted to Left to Solve.
