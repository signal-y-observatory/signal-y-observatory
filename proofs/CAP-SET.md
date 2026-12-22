# Cap-set spectrum: the proof shape

**Question.** Why does the spectrum structure force a contradiction for a sufficiently dense cap set with no strong increments? [Original question](https://mathoverflow.net/questions/201269) · [Bateman–Katz, Sections 7–8](https://arxiv.org/pdf/1101.5851#page=30)

## What moves

In the frequency space, a piece is a set of offsets in a common subspace H, translated by its label. Each frequency stays tied to its original piece. Different labels can have the same reading in the quotient by H, so the sampler counts distinct nonzero readings, not labels. The original affine density ceiling is on the spatial side; the annihilator connects it to the frequency span.

## Why the estimates conflict

Each supported draw of the surviving offsets carries many distinct large coefficients. This forces a lower bound on one average overlap payoff. The rank-local spectrum bounds make it hard for two draws to accumulate a large common span; the original density ceiling limits the contribution of the modes that do overlap. The upper and lower arguments compare the same payoff on the same surviving pool, including the self-pair contribution.

## What Lean checks

| Step | Proof | Boundary |
| --- | --- | --- |
| Small subspace → Fourier count | [SmallSubspaceSpectrum](../reports/left-to-solve/problems/entries/h/7/how-is-the-structure-of-spectrum-in-cap-sets-wit--78f44589a70c/SmallSubspaceSpectrum.lean) | Uses the original affine density ceiling, and excludes the zero frequency. |
| Disjoint pieces → local label count | [LocalSpectrumPacking](../reports/left-to-solve/problems/entries/h/7/how-is-the-structure-of-spectrum-in-cap-sets-wit--78f44589a70c/LocalSpectrumPacking.lean), [LocalLabelSpectrum](../reports/left-to-solve/problems/entries/h/7/how-is-the-structure-of-spectrum-in-cap-sets-wit--78f44589a70c/LocalLabelSpectrum.lean) | Counts only subspaces containing H within the rank budget. The source multiplier has exponent f + 2e. |
| Delete bad fibers → keep one draw pool | [SurvivingQuotientPool](../reports/left-to-solve/problems/entries/h/7/how-is-the-structure-of-spectrum-in-cap-sets-wit--78f44589a70c/SurvivingQuotientPool.lean), [SurvivingDrawWitnesses](../reports/left-to-solve/problems/entries/h/7/how-is-the-structure-of-spectrum-in-cap-sets-wit--78f44589a70c/SurvivingDrawWitnesses.lean) | Keeps the exact source piece behind each reading; no whole-space sparsity. |
| Compare both bounds using that pool | [SamePoolContradiction](../reports/left-to-solve/problems/entries/h/7/how-is-the-structure-of-spectrum-in-cap-sets-wit--78f44589a70c/SamePoolContradiction.lean), [SourceExponentContradiction](../reports/left-to-solve/problems/entries/h/7/how-is-the-structure-of-spectrum-in-cap-sets-wit--78f44589a70c/SourceExponentContradiction.lean) | The proof tracks the rank, normalization, and rounded numerical budgets. |
| Feed the original pieces into the cutoff | [SpectrumCutoffHandoff](../reports/left-to-solve/problems/entries/h/7/how-is-the-structure-of-spectrum-in-cap-sets-wit--78f44589a70c/SpectrumCutoffHandoff.lean) | The disjoint pieces and the density regime are inputs. The widened loss f + 2e must fit 1/576. |
| Extract disjoint pieces from a finite cover | [SpectrumPieceExtraction](../reports/left-to-solve/problems/entries/h/7/how-is-the-structure-of-spectrum-in-cap-sets-wit--78f44589a70c/SpectrumPieceExtraction.lean) | Fixes the supplied centers and common offset set. Checks disjointness, exact recovery, and the leftover budget. |
| Count enough disjoint pieces | [SpectrumCoverBudget](../reports/left-to-solve/problems/entries/h/7/how-is-the-structure-of-spectrum-in-cap-sets-wit--78f44589a70c/SpectrumCoverBudget.lean) | The supplied cover bounds imply both target sizes with denominator 2B^2. Center counting uses disjoint source blocks. |
| Choose one common offset set | [CommonSpectrumCover](../reports/left-to-solve/problems/entries/h/7/how-is-the-structure-of-spectrum-in-cap-sets-wit--78f44589a70c/CommonSpectrumCover.lean) | Uses one original witness per point; distinct covered mass satisfies the quadratic counting bound. |
| Count the common difference universe | [PopularDifferenceEnergy](../reports/left-to-solve/problems/entries/h/7/how-is-the-structure-of-spectrum-in-cap-sets-wit--78f44589a70c/PopularDifferenceEnergy.lean) | Exact eight-point witnesses give the linear universe bound from the energy and popularity envelopes. |
| Bound the span of the selected offset set | [SmallDifferenceSpan](../reports/left-to-solve/problems/entries/h/7/how-is-the-structure-of-spectrum-in-cap-sets-wit--78f44589a70c/SmallDifferenceSpan.lean) | Explicit rank bound from the small-difference ratio; preserves the original cover and its mass. |
| Mixed energy to a restricted difference graph | [MixedEnergyGraph](../reports/left-to-solve/problems/entries/h/7/how-is-the-structure-of-spectrum-in-cap-sets-wit--78f44589a70c/MixedEnergyGraph.lean) | Exact quadruple partition, popular-difference threshold and graph density; not yet the asymmetric extraction. |
| Extract a small-difference subset | [RestrictedGraphPaths](../reports/left-to-solve/problems/entries/h/7/how-is-the-structure-of-spectrum-in-cap-sets-wit--78f44589a70c/RestrictedGraphPaths.lean) | Exact four-edge recovery, averaging and pruning; polynomial loss when the edge-difference pool is small relative to the vertex set. |
| Cover a source block with retained offsets | [PopularOffsetCover](../reports/left-to-solve/problems/entries/h/7/how-is-the-structure-of-spectrum-in-cap-sets-wit--78f44589a70c/PopularOffsetCover.lean) | Popularity and disjoint pieces give a distinct cover with explicit center and mass bounds. |
| Stabilize the asymmetric popularity scale | [PopularityScale](../reports/left-to-solve/problems/entries/h/7/how-is-the-structure-of-spectrum-in-cap-sets-wit--78f44589a70c/PopularityScale.lean) | Popularity forces mixed energy; bounded nested growth supplies a scale for extraction and coverage. |
| Bound the initial popular pool | [PopularPoolRankBound](../reports/left-to-solve/problems/entries/h/7/how-is-the-structure-of-spectrum-in-cap-sets-wit--78f44589a70c/PopularPoolRankBound.lean) | Counts only low-rank translates; checks the original pool bound under explicit growth and rank budgets. |
| Recover mixed energy and refine the second pool | [MixedPoolRecovery](../reports/left-to-solve/problems/entries/h/7/how-is-the-structure-of-spectrum-in-cap-sets-wit--78f44589a70c/MixedPoolRecovery.lean) | Reflects original endpoint witnesses, bounds projection multiplicity, and counts surviving energy at the second threshold. |
| Select near-disjoint original source slices | [NearDisjointSource](../reports/left-to-solve/problems/entries/h/7/how-is-the-structure-of-spectrum-in-cap-sets-wit--78f44589a70c/NearDisjointSource.lean) | Representation caps force a large covered union; explicit endpoint deletion losses preserve aggregate energy and supply the second-level threshold. |

**Open.** Transfer the retained local energy to the original block at the second-level threshold; bind remaining source scale and non-smoothing inputs.

[Problem report](../reports/left-to-solve/problems/entries/h/7/how-is-the-structure-of-spectrum-in-cap-sets-wit--78f44589a70c/README.md) · [Scale audit](../reports/left-to-solve/problems/entries/h/7/how-is-the-structure-of-spectrum-in-cap-sets-wit--78f44589a70c/SCALE-AUDIT.md)
