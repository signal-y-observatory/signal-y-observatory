# Why does the large spectrum contradict a dense cap set with no strong increments?

[Original MathOverflow question](https://mathoverflow.net/questions/201269) · [Bateman–Katz, Sections 7–8](https://arxiv.org/pdf/1101.5851#page=30) · [Proof shape](../../../../../../../proofs/CAP-SET.md) · [Scale audit](SCALE-AUDIT.md)

## Original question

Let A be a cap set in F₃ⁿ with density ρ = n⁻¹⁻ε. The question asks why a large spectrum organized into many disjoint translated pieces of a small common subspace is incompatible with an upper bound on the density of every low-codimension affine slice. It asks for the intuition behind Section 8, rather than a new cap-set bound.

## What moves and what stays fixed

A frequency piece has the form λ + Oλ, with Oλ contained in H. Its frequencies are distinct, belong to the original spectrum, and carry substantial Fourier coefficients. The pieces can share a reading modulo H; the quotient sampler must count distinct readings, not assume distinct labels give distinct cosets.

The annihilator H⊥ takes us to the point space. Two points share an affine fiber precisely when their difference belongs to H⊥. The original cap set, normalization, and Fourier threshold stay fixed.

## Why the contradiction occurs

A single large coefficient says only that there is a bias. The structure theorem supplies many biases that are organized in the same small set of directions. Parseval transfers their total squared magnitude to the average energy on the affine fibers of A.

The density ceiling limits the fluctuations of those fibers. Removing sparse fibers costs little total mass, so most of the original frequency pieces retain their witnesses. Selecting offsets from those surviving pieces gives spans carrying substantial Fourier mass. On average two such spans must share enough mass to account for their individual energies. But the local sparsity bound makes shared rank expensive, and the density ceiling bounds the contribution of each shared mode.

The two estimates concern the same retained fibers, the same offset pool, and the same overlap payoff. The lower estimate is larger than the upper estimate for sufficiently small exponent losses and sufficiently large n. This is why the organization of the coefficients matters; a count of large coefficients alone does not give this contradiction.

## Checked result and exact scope

- **The question's conditional implication:** [SpectrumCutoffHandoff.lean](SpectrumCutoffHandoff.lean), theorem `Pieces.contradict_original`, proves the Section 8 contradiction from disjoint pieces, explicit rank and size envelopes, the density bounds, and the paper's affine no-strong-increments hypothesis with factor 20d/n. It derives the required rank-local label bound, rather than requiring a bound across every subspace.
- **End-to-end source construction:** [SpectrumSourceContradiction.lean](SpectrumSourceContradiction.lean), theorem `eventual_affine_increment`, proves that for some ε > 0 and an ambient dimension threshold, a cap set of density at least n⁻¹⁻ε has a slice of codimension d ≤ n/2 with density greater than ρ(1+d/n). It constructs the source pieces rather than assuming them.
- **Important distinction:** Definition 1.3 of Bateman–Katz uses ρ(1+20d/n). The end-to-end proof above uses the stronger absence-of-increments hypothesis ρ(1+d/n). An increment above the latter threshold need not exceed the former. The original question's conditional implication is checked at the paper's coefficient 20, but the entire proof of Theorem 1.4 under that coefficient, and the global density bound of Theorem 1.1, are not claimed.
- **Sparsity:** the literal all-subspaces label bound in the question cannot hold together with its piece count when the small exponent is sufficiently small. The checked argument uses only low-rank preimages containing H, as required by the sampler. This is the scope of Proposition 3.3.

The catalog's [global Plancherel proof](https://github.com/lefttosolve2/open-math-agents/pull/288816/files) bounds the number of large coefficients but does not establish their arrangement or the affine-fiber contradiction. It is a separate result.

## Proof route

| Stage | Lean entry point | What is preserved |
| --- | --- | --- |
| Original spectrum and robust moments | [RobustNonSmoothingSource](RobustNonSmoothingSource.lean), [SpectrumSourceTrace](SpectrumSourceTrace.lean) | Actual nonzero frequency addresses and magnitude threshold. |
| Affine extraction and finite descent | [SpectrumTrimmedOrbit](SpectrumTrimmedOrbit.lean), [SpectrumRankBudget](SpectrumRankBudget.lean) | Original graph endpoints, displacement, and finite rank budget. |
| Second-level differences | [SpectrumAllAnchors](SpectrumAllAnchors.lean), [SpectrumWideSecondLevel](SpectrumWideSecondLevel.lean), [SpectrumSecondDensity](SpectrumSecondDensity.lean) | Original blocks and selected witnesses; exact membership in the second-level pool. |
| Common affine span | [SpectrumAssembleBlocks](SpectrumAssembleBlocks.lean), [SpectrumAssemblyScale](SpectrumAssemblyScale.lean) | Disjoint translated pieces of one span; exact membership, partition, rank and size. |
| Fiber energy and comparison | [OriginalScaleContradiction](OriginalScaleContradiction.lean), [SpectrumCutoffHandoff](SpectrumCutoffHandoff.lean), [SpectrumAssemblyCutoff](SpectrumAssemblyCutoff.lean) | Same retained fibers, offset pool, and payoff on both sides. |
| Uniform dimension threshold | [SpectrumSourceContradiction](SpectrumSourceContradiction.lean) | All source and cutoff thresholds and the exact stronger source hypothesis. |

The 49 source-spectrum files have been checked in Lean 4.33.1 at trust level zero. The final declarations use only standard Lean axioms. [Full proof map](../../../../../../../proofs/CAP-SET.md) and [scale audit](SCALE-AUDIT.md) distinguish the earlier conditional checkpoints from the joined proof.

## Remaining gate

To establish the paper's entire source-to-contradiction argument at coefficient 20, carry that constant through the original Fourier coefficient, spectrum-count, moment and source-size budgets. The conditional Section 8 argument already uses coefficient 20. Nothing has been submitted to Left to Solve or MathOverflow.
