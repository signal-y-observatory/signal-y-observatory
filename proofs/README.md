# Proof area

Start with what moves and what stays fixed. Follow the shape to its proof, and check where that proof stops.

| Shape | What stays fixed | Where to look |
| --- | --- | --- |
| Common shifts and bounded walks | Both endpoints can move while their directed difference stays fixed. A move budget bounds the reachable anchors, not the number of paths to each anchor. | [Affine movement](../SignalY/AffineTranslationMovement.lean), [path witnesses](../SignalY/AffinePathWitness.lean), [discrete balls](../BALL-GRAPH.md) |
| Projection, residue, and recovery | Different sources can share one reading. A witness distinguishes the source when the reading alone cannot. | [Basic checks and ternary recovery](../EXAMPLES.md#the-basic-checks), [occurrence and residue audits](FILES.md) |
| Cages, roots, and unfolding | The operation acts on an exact finite carrier. The fold may merge readings; the retained coordinate, side, or facet tag records what it lost. | [Cage models](../EXAMPLES.md#cage-models), [root systems and unfolding](../EXAMPLES.md#root-systems-and-unfolding) |
| Channel readings | An input change can leave both readings fixed. Changing probabilities or feedback changes a different part of the question. | [Broadcast examples](../EXAMPLES.md#broadcast-channels) |
| Identities and series | Keep the object, index, and hypotheses attached to each identity as it is rewritten or specialized. | [Ramanujan proof record](../RAMANUJAN.md) |
| Affine configurations, incidence, and metric bounds | The same affine carrier can support different targets. Keep metric conditions and source hypotheses explicit rather than treating them as affine invariants. | [Left to Solve proofs by shape](LEFT-TO-SOLVE.md) |
| Fourier spectrum and sampled spans | Translations of a common direction supply pieces, quotient readings can collide, and the lower and upper estimates must use the same surviving pool. | [Cap-set proof map](CAP-SET.md) |

**What counts as checked?** Follow the linked proof record. A checked reduction or example is not a proof of its parent question. A source result replayed here is identified as upstream work. Files that state questions or reproduce historical experiments are not counted as solved theorems.

[Lean file index](FILES.md) lists the tracked sources. [Verification](../VERIFICATION.md) records how checks were run and distinguishes replays from saved evidence.
