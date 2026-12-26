# Midpoint audit: repository-wide proof map

**Original problem → proved common relationship → remaining gate.**

A midpoint is a recoverable mathematical connection between the source and the target. It need not be a numerical midpoint. Begin by opening the whole problem, then work backward from the target to a known relationship and forward from the original hypotheses to the same relationship. If the carriers, hypotheses, or witnesses do not agree, do not merge them.

This is the organizing principle for the entire repository. It keeps the original question, label, proof file, and scope intact; the index connects shared work without duplicating it.

**Immediate eventuality:** [resolve and submit all eligible Pending proofs](../reports/left-to-solve/PENDING.md). Use the midpoint audit to remove real remaining gates, not to accumulate more equivalent supporting statements.

## Audit register

- [All 793 public Lean source paths](MIDPOINT-SOURCES.tsv): one row per distinct file from [FILES.md](FILES.md), with its original track and a preliminary affine-family placement. Eighteen relevant source bodies were read in the 26 December rescan; all other rows are explicitly pending theorem-level audit, not counted as proved. Mixed tracks are left mixed.
- [All 50 Grand Challenges](../reports/left-to-solve/grand-challenges/MIDPOINTS.md): original target, shared research, remaining gate, catalog and source references grouped by affine family.
- [Reviewed Left to Solve proof tracks](LEFT-TO-SOLVE.md) and [full 49,602-entry intake](../reports/left-to-solve/problems/README.md): original statements remain in their own places; full semantic classification remains ongoing.
- [Verification record](../VERIFICATION.md): retain exact evidence, not a file count as a proof count.

### Public source coverage by existing track

| Affine family | Indexed files (track-level) |
| --- | ---: |
| Iterated and conditional transport | 10 |
| Additive relations and spectral counts | 143 |
| Affine combinations and generation | 77 |
| Coordinate change and displacement | 11 |
| Projection, fibers and residues | 7 |
| Incidence, intersection and coverage | 44 |
| Mixed / theorem-level audit pending | 501 |
| **Total** | **793** |

The assignments above are source-track routing, not individual theorem certification. The 250-file library and other mixed sections are not assigned a shape based solely on filenames. They must be read and rebound theorem by theorem. Staged/unpublished research is retained separately and will be reconciled without overwriting the public proof receipts.

## Shared relationships

| Shape | Established midpoint and evidence | Remaining gate when transferred |
| --- | --- | --- |
| Coordinate change and displacement | [Locked translation](../SignalY/AffineTranslationMovement.lean), [inverse recovery](../SignalY/AffineLinearReconstruction.lean), [centered reflection](../SignalY/SetspaceCentered.lean): common translation cancels; exact inverse recovers the original input; reflected coordinates negate about the center. | Original metric, primality, polynomial inverse or global geometric conditions must still hold. |
| Affine combinations and generation | [Cage edge interpolation](../BUCKYBALL.md), [Gaudiene subdivision](../GAUDIENE-PROJECTION.md), [lattice volume](../reports/left-to-solve/problems/entries/c/3/counting-lattice-polytopes-by-volume--30bb25bf90cd/README.md): barycentric coefficients and determinant-scaled ratios recover original relations. | Actual site distinctness, incidence, physical realizability and joint dimension/volume bounds remain specific. |
| Projection, fibers and residues | [Exact residue lift](../SignalY/ExactResidueLift.lean), [gluing rank](../reports/left-to-solve/problems/entries/n/0/necessary-and-sufficient-conditions-for-affine-m--01bc0c483e78/README.md), [broadcast projection](../BROADCAST-PROJECTION.md): explicit correction fibers and lost-rank witnesses recover the source when enough information is retained. | Rank alone is not complexity; congruence membership is not prime distribution; capacity proof only covers its stated channel. |
| Iterated and conditional transport | [Path composition](../SignalY/AffinePathComposition.lean), [discrete balls](../BALL-GRAPH.md), [Collatz finite itinerary](../reports/affine/iterated-transport/collatz/README.md): composition retains intermediate labels and exact membership. | Arbitrary reset, infinite convergence and noncommutative diameter are separate gates. |
| Incidence, intersection and coverage | [Finite incidence](../reports/left-to-solve/finite-incidence/README.md), [binary flat recovery](../reports/left-to-solve/problems/entries/c/5/covering-all-but-k-points-with-affine-subspaces--5b0fb4f55882/README.md): actual intersection counts, recoverable cell labels, exact omitted points. | Existence of new configurations, including the Hadamard balanced block family, is not given by the counting identities. |
| Additive relations and spectral counts | [Cap-set spectrum](CAP-SET.md), [Green 50](../reports/left-to-solve/problems/entries/b/1/ben-green-s-open-problem-50--14ea37abe77b/README.md), [Goldbach finite mass](../reports/left-to-solve/grand-challenges/submission-ready/README.md): exact translated pieces and multiplicities, finite residue mass. | The unrestricted sumset codimension, infinite prime cancellation and binary entropy estimates remain distinct. |

## Other repository surfaces

The same audit travels through [examples](../EXAMPLES.md), [all cage families](../CAGE-FAMILIES.md), [Ramanujan](../RAMANUJAN.md), [architecture](../ARCHITECTURE.md), [technical traversal](../README-TECHNICAL.md), [working language](../guides/AI-WITH-LANGUAGE.md), and the [viewer](../tools/proof-view/DISCRETE-REFERENT-BALLS.md). Keep each existing source and proof boundary: the mathematical kernel is reusable, the UI observation, empirical model, infinite series, and conversational evidence are not automatically the same theorem.

## How to advance an audit

1. State the original problem and what moves; retain the target, coordinates, hypotheses and original source.
2. Recover the midpoint in the existing repository: exact theorem, carrier and admissible conditions, not just a similar name.
3. Join the two directions; identify the first genuinely missing condition. Record whether a witness is checked, conditional, refuted, or still unknown.
4. Check in Lean under the appropriate source and axioms. Update the original proof record and source-register row. A successful kernel check is evidence about its formal statement, not proof of an unmodeled claim.
5. Stop repeating once the midpoint is recovered. If the residual gate cannot be advanced, retain it and select another.

**Next box:** Hadamard, backward from the required block intersections; do not repeat the checked incidence/Gram relationship.
