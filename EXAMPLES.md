# Signal Y examples

Start with a shift, then a projection, then a bounded walk. The other examples are grouped by what they change. Each report says what its Lean file checks and what remains outside that check.

## The basic checks

| Example | Question it answers |
| --- | --- |
| [Common shift in the Windows viewer](tools/proof-view/DISCRETE-REFERENT-BALLS.md) | Does moving both endpoints by the same amount preserve their directed difference? |
| [Ternary affine displacement](SignalY/AffineTranslationMovement.lean) | What does the formal displacement statement say in the ternary model? See `movementPair_displacement`. |
| [Ternary recovery](tools/proof-view/LAYER-EVIDENCE.md) | When two sources share a projected value, what distinguishes the witnessed source? This is a separate replay from the viewer's integer shift. |
| [Discrete balls](BALL-GRAPH.md) | Which anchors can be reached within a move budget? A reachable anchor does not identify the walk that reached it. |

## Cage models

[**Cage families by affine operation**](CAGE-FAMILIES.md) maps the existing examples, classical fullerene isomers, theoretical and generalized cages, and degree/girth graph cages. The operation, original carrier and recovery witness determine placement; the molecular formula does not.

| Affine operation | Existing model and recovery check |
| --- | --- |
| Project a fixed ideal carrier | [C20 dodecahedral cage](C20-FOLD.md): keep the missing height side to distinguish projected sites. |
| Create sites by oriented-edge interpolation | [C60 buckyball](BUCKYBALL.md): truncate the icosahedron, retain the original oriented edge, then check reachability on the new cage graph. |
| Subdivide selected edges, then project | [Gaudiene C72](GAUDIENE-PROJECTION.md): retain parent junctions, subdivide selected edges, and recover sites with the retained height. |
| Reflect and project labels on a fixed graph | [Cubene](CUBENE-FOLD.md) and [1,7-quadricyclene](QUADRICYCLENE-FOLD.md): exact label and side recovery in a shared Lean file, not molecular coordinates. |

The family map keeps theoretical models, graph-generation completeness and chemical realization separate from the five existing mathematical certificates.

## Root systems and unfolding

| Example | Where the information changes |
| --- | --- |
| [E₈ reflection](E8-FOLD.md) | A linear reading identifies reflected roots; a side witness distinguishes them. |
| [E₈ to H₄](H4-FOLD.md) | The linear map keeps 240 distinct images on two shells. Normalizing to one shell merges pairs; the shell bit recovers the image. |
| [24-cell unfolding](24-CELL-OVERLAP.md) | Two points from different facet charts share one unfolded reading. Lean checks the selected overlap, not the entire unfolding. |
| [24-cell chain recovery](24-CELL-RECOVERY.md) | Check all thirteen hinges and recover exactly the two tagged sources of one overlap reading. |
| [Hurwitz shell inversion](RADIAL-INVERSION.md) | Inversion on one shell has a fixed scale. Keeping only the radius loses direction; the off-shell example shows why the displacement rule does not extend unchanged. |

## Broadcast channels

Follow in order. Each step changes one part of the channel or the decoding task.

1. [Deterministic projection](BROADCAST-PROJECTION.md): discard a bit neither receiver observes and preserve both readings. This is a bounded example, not a general capacity algorithm.
2. [Shared erasure](BROADCAST-ERASURE-PROJECTION.md): keep the possible readings but change their probabilities.
3. [Shared versus independent erasures](BROADCAST-ERASURE-COUPLING.md): keep individual reception laws fixed and compare separate decoding with pooled outputs.
4. [Public feedback](BROADCAST-ERASURE-FEEDBACK.md): use prior delivery flags to select a repair transmission without pooling the readings.
5. [Symmetric feedback family](BROADCAST-FEEDBACK-FAMILY.md): vary how often at least one receiver gets the shared bit, keeping each receiver's success rate fixed.
6. [Finite repair](BROADCAST-FINITE-REPAIR.md): verify each decoded prefix and pending suffix for any finite erasure trace.
7. [Finite round and resume](BROADCAST-FINITE-ROUND.md): reconstruct packets in their original positions and check what stays unresolved after interruption.

The Lean files check the specified finite, algebraic, or code-transfer statements. The reports give separate mathematical arguments for asymptotic capacity.

## Formula studies

[Ramanujan: The Shape of Mathematical Thought](RAMANUJAN.md) is a separate reading path, with its own formula examples and declaration register.

## External problem intake

[Left to Solve](reports/left-to-solve/README.md) keeps the original statements, checked work, and remaining obligations together. The first entry follows [Erdős 723](reports/left-to-solve/erdos-723/README.md) to the order-10 case.

[Verification record](VERIFICATION.md) · [Architecture](ARCHITECTURE.md) · [Repository overview](README.md)
