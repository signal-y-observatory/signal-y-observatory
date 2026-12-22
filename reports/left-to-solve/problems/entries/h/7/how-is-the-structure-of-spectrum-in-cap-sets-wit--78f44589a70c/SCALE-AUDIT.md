# Scale audit for the finite comparison

[Bateman–Katz, Section 8](https://arxiv.org/pdf/1101.5851#page=35) use draws of order N^(2/3) and families on the scale N^(8/3), with small exponent losses. Their [Theorem 7.1](https://arxiv.org/pdf/1101.5851#page=30) gives disjoint translated frequency pieces and ambient sparsity. Those are source statements, not Lean declarations in this example. The calculation below chooses explicit power envelopes for the finite comparison; it does not assign a numerical value to the paper’s exponent-loss function or its hidden constants.

Write N = u^288 and t = u^48. This is a change of units, not a restriction to perfect-power dimensions. Assume u ≥ 200, and choose d between u^192/2 and u^192, with family size M ≥ u^768. Use slope τ = 20u^−288 from [Definition 1.3](https://arxiv.org/pdf/1101.5851#page=2) and cutoff loss b = u^−280. The following explicit input envelopes are sufficient for this audit:

| Original input | Envelope used |
| --- | --- |
| Density ρ | u^−289 ≤ ρ ≤ u^−287 |
| Frequency subspace rank h, ambient sparsity L | h, L ≤ u |
| Number P of original pieces | P ≥ u^575 |
| Coefficients per piece and initial magnitude | At least 2m and 2s, with m ≥ u^287 and s ≥ ρu^−289 |

These envelopes leave room for fixed constants in asymptotic estimates when the source exponents are strictly inside the chosen margins. That conversion is not checked here. Disjointness, the recorded quotient class of each piece, and the original affine increment hypothesis are structural inputs, not consequences of the table.

## Where the margins come from

- **Deletion and sampling.** The cutoff gives ε = hτ ≤ 20u^−287 and δ ≤ ρε/b ≤ 20ρu^−7. Therefore the piece-loss charge δ/(ms²) is at most 20u^573. The zero-offset charge hL is at most u². The collision and span caps give B = (h+1)L ≤ 2u² and C_count = (2d+h)L ≤ 3u^193, so the sampling requirement B(d+1+C_count t⁷) is at most 10u^531. Their sum fits under u^575.
- **Density and codimension.** The retained ceiling hi = ρ(1+ε) is at most 2ρ, and the retained density floor is at least ρ/2. The original codimension requirement is no larger than h+d ≤ 2u^192, below N/2. The pointwise requirement h+1 fits the same bound.
- **Lower payoff.** Put γ=(h+1)τ+b and ζ=(h+d)τ+b. Then γ≤41u^−280 and 10u^−96≤ζ≤41u^−96. Thus the raw span cap C=hi·ρ·ζ lies between 10ρ²u^−96 and 82ρ²u^−96. Choose q=ρu^−100 and η=u^−4. Then q·hi<C, and q·hi+η(C−q·hi)≤84ρ²u^−100≤ρ²u^−99/2≤dm s². Also ηq≥u^−393≥t^−9.
- **Upper payoff.** The pointwise cap 4ργ² is at most 6724u^−847≤t^−17. The self-pair contribution 4hiζ/M is at most 328u^−1151≤t^−20. These are different bounds; the second includes the family-size divisor.

[PaperScaleMargins.lean](PaperScaleMargins.lean) checks the finite numerical comparisons in these rows. [ScaleEnvelopeBridge.lean](ScaleEnvelopeBridge.lean) now checks the transfer from the original table to the padded power estimates and finite margins. No full formalization of Theorem 7.1 or of the paper’s cap-set proof is claimed.

## What still comes from the paper

[OriginalScaleContradiction.lean](OriginalScaleContradiction.lean) feeds the checked margins into the same-pool contradiction. It does not need additional assumptions about the retained fibers, surviving pool, or the normalized payoff. The codimension bound uses floor(N/2), including when N is odd.

- [Definition 1.3 and Theorem 1.4](https://arxiv.org/pdf/1101.5851#page=2) supply the setup: the affine no-increment ceiling at slope 20/N and the density regime under consideration. The exact two-sided density envelope still needs a Lean derivation.
- [Theorem 7.1](https://arxiv.org/pdf/1101.5851#page=30) supplies the shape of the input: a frequency subspace, many disjoint translated pieces of the spectrum, and a bound on labels in each subspace. [Definition 3.1](https://arxiv.org/pdf/1101.5851#page=9) and [Section 8](https://arxiv.org/pdf/1101.5851#page=33) connect membership in the spectrum to the coefficient threshold. These estimates have not been converted in Lean to the explicit envelopes, including the factors of two in the size and magnitude thresholds.
- The draw size and family size are parameters of the proof, not properties of the cap set. Their integer choices at the audited scales are separate from the structure theorem.

## Fixed constants and integer choices

Write N = v^576 and u = v². The bounds from [Theorem 7.1](https://arxiv.org/pdf/1101.5851#page=30) have the following input form: h and the sparsity multiplier are at most C F; the number of pieces is at least N²/(C F); each piece has at least N/(C F) coefficients. Here F is the small power of N in the structure estimates. The corresponding density bounds are 1/(C N E) and C/N, with E the small power from the lower-density hypothesis (and the upper bound from [the Meshulam estimate discussed after Proposition 3.2](https://arxiv.org/pdf/1101.5851#page=8)). The restriction E,F ≤ v gives the weaker exponents in the Lean file. On paper it follows for N ≥ 1 if both small exponents are at most 1/576; the last section below checks the real-exponent comparison in Lean.

The [spectrum definition](https://arxiv.org/pdf/1101.5851#page=8) yields a magnitude bound of the form ρ²/c. If the density lower bound is 1/(D v^577), the constant needed in the resulting bound ρ/(C v^577) can be taken at least D c. Enlarge C to cover that product and the other fixed constants. Lean verifies that v ≥ 4C and v² ≥ 200 suffice for the integer and coefficient thresholds: take m = ceil(v^574), L = ceil(Cv), s = ρ/v^578, d = floor(v^384), and M = ceil(v^1536). The proof checks at least 2m coefficients per piece, magnitude at least 2s, rounded sparsity, and v^384/2 ≤ d ≤ v^384. This discharges constant absorption and rounding given the explicit source estimates, not Theorem 7.1 itself.

## Conditional contradiction at the source scales

[SourceExponentContradiction.lean](SourceExponentContradiction.lean) proves the small-power comparison for real exponents and applies the rounded parameters to the cutoff theorem. It binds N to the ambient dimension, uses the original slope 20/N through codimension floor(N/2), and takes the family index type to have exactly the rounded size M. The proof uses exponents at most 1/576, v² ≥ 200, and v ≥ 4C², where N = v^576 and C bounds the source constants before charging the density and magnitude constant product. It does not choose a numerical epsilon in the published theorem, construct the original spectrum pieces, or prove the full cap-set result.

## Sparsity scope correction

Read literally for every subspace, the sparsity sentence in [Theorem 7.1](https://arxiv.org/pdf/1101.5851#page=30) would bound the entire label set by N·L, where L is the sparsity multiplier. The required label count is at least N²/L. These inequalities are incompatible when L² < N, which Lean checks at the audited source scales. The older cutoff theorem kernel-checks as an implication, but its all-ranks hypothesis cannot be justified from the intended structure argument.

[Proposition 3.3](https://arxiv.org/pdf/1101.5851#page=10) is restricted to dimension at most floor(N/2), and the [sampling argument](https://arxiv.org/pdf/1101.5851#page=36) only uses spans from two draws. The source statement requires sparsity only on the preimages containing H that fit the dimension limit. It keeps the density threshold constant separate from the constants in the conclusion. The rank-local quotient lemma checks the zero and collision counts and bounds the two-list draw pool using preimage ranks at most 2d + dim H. Lean also checks that this rank fits floor(N/2) under the rounded scales.

The cutoff now uses the same local interface as the quotient pool. Every estimate takes the surviving labels from the same source set. The zero-offset count uses H itself, and the collision and two-draw estimates use quotient preimages containing H of rank at most 2d + dim H. The rounded draw fits floor(N/2). Lean checks the end-to-end implication from the rank-local structure data to the contradiction; it does not construct those data from the cap-set hypotheses.

[LocalSpectrumPacking.lean](LocalSpectrumPacking.lean) checks the counting step in the proof of Theorem 7.1. For W containing H, summing the sizes of the disjoint pieces whose labels lie in W costs no more than the spectrum in W. Thus a per-rank spectrum cap B gives a per-rank label cap B/m when the pieces have size at least m > 0. Lean checks the transfer to any cutoff multiplier L satisfying B <= Lm. The local spectrum estimate, its constants, and piece existence are not proved by this count.

[SmallSubspaceSpectrum.lean](SmallSubspaceSpectrum.lean) applies the existing density-variance bound to the original cosets of the annihilator. It identifies their codimension with the rank of W and matches the quotient coefficients to the original ambient coefficients, excluding the trivial character. At slope tau the squared energy is at most rho^2 dim(W) tau, so the spectrum threshold rho^2/C gives the cap dim(W) C^2 tau/rho^2. The conversion to the paper's exponent envelope and the existence of its disjoint pieces are separate.

[LocalLabelSpectrum.lean](LocalLabelSpectrum.lean) checks the constant handoff from the original density bound and the disjoint piece sizes to local label sparsity. The spectrum cap per rank is Cs^2(20/N)/rho^2; divide it by the minimum piece size. With source envelopes 1/(Cd N N^e) and N/(Cp N^f), respectively, the multiplier is at most 20 Cs^2 Cd^2 Cp N^(f+2e). The magnitude threshold uses Cs throughout this derivation; a larger cutoff constant must not be fed back as a new threshold in the count.

[SpectrumCutoffHandoff.lean](SpectrumCutoffHandoff.lean) closes the conditional handoff. The cutoff constant dominates 1, the three original constants, and 20 Cs^2 Cd^2 Cp. Increasing the permitted cutoff exponent to f+2e preserves the original size and rank inequalities when N is at least 1 and e is nonnegative. The local spectrum count is made at the original threshold, before monotonicity is used to satisfy the cutoff threshold. Both e and f+2e must fit 1/576. The dimension-size and density bounds remain explicit. The next source obligation is extracting the original disjoint pieces, not reproving their local sparsity.

[SpectrumPieceExtraction.lean](SpectrumPieceExtraction.lean) checks the finite extraction in the proof of [Theorem 7.1](https://arxiv.org/pdf/1101.5851#page=31). A center is retained only if its translate contains at least m new points. Lean checks that the pieces are disjoint, that subtracting the original center recovers the offsets in H, and that the covered subset splits exactly into the pieces and the remainder. The exact budget is `covered.card ≤ centers.card * (m - 1) + labels.card * K.card`, where K is the common offset set. This uses a supplied cover; it does not derive the source cover or the cutoff-scale label count.

[SpectrumCoverBudget.lean](SpectrumCoverBudget.lean) checks the exact size step of [Theorem 7.1](https://arxiv.org/pdf/1101.5851#page=31). Let N be the dimension and B a positive integer covering the source losses. If the covered mass is at least N^3/B, the center count at most B*N^2, and the common offset set has at most B*N points, take m = floor(N/(2*B^2))+1. Lean proves that the allowed remainder budget is at most half the covered mass. Both the label count and each piece size satisfy the required scale with denominator 2*B^2: at least N^2/(2*B^2) labels and N/(2*B^2) offsets per piece. The original labels and offsets are recovered without changing H. A separate bound counts the union of centers from the disjoint blocks in Theorem 6.10: if N times each center count is at most Q times its block size and the total spectrum has at most R*N^3 points, the union has at most Q*R*N^2 centers. This step does not establish the common cover, its mass, or the rank bound from the cap-set hypotheses.
