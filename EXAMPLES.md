# Examples by affine operation

Start with the operation, then follow it into a concrete carrier. The same operation can reappear in a chemical model, an arithmetic orbit or a communication channel. Each link retains its original question and proof scope.

[Midpoint audit](proofs/MIDPOINTS.md): compare the original example, the shared checked relationship, and the additional condition required by each model.

## Translation and change of coordinates

| Example | What stays fixed |
| --- | --- |
| [Common shift in the Windows viewer](tools/proof-view/DISCRETE-REFERENT-BALLS.md) | The directed difference under common translation. |
| [Ternary affine movement](SignalY/AffineTranslationMovement.lean) | The locked displacement in the stated ternary model. |
| [Discrete balls](BALL-GRAPH.md) | The allowed step rule and displacement; a budget bounds reachable anchors, not their path identity. |

## Affine combinations and new sites

| Example | What changes and what must be retained |
| --- | --- |
| [C60 buckyball](BUCKYBALL.md) | Oriented-edge interpolation creates sites; keep the parent edge and check the new graph. |
| [Gaudiene C72](GAUDIENE-PROJECTION.md) | Subdivision retains junctions and creates new sites; record parent edge, interpolation fraction and projected height. |
| [Finite affine configurations](reports/left-to-solve/finite-affine-configurations/README.md) | Add points, complete patterns or count midpoint configurations under distinct original hypotheses. |

## Projection, fibers and residues

| Example | Information lost and recovered |
| --- | --- |
| [Ternary recovery](tools/proof-view/LAYER-EVIDENCE.md) | Two sources share a reading; distinguish the witnessed source. |
| [C20 dodecahedral cage](C20-FOLD.md) | Height distinguishes projected sites on the ideal carrier. |
| [Cubene](CUBENE-FOLD.md) and [1,7-quadricyclene](QUADRICYCLENE-FOLD.md) | Reflect and project labels on a fixed graph; recover the label, not a measured molecular coordinate. |
| [E8 reflection](E8-FOLD.md) | A linear reading identifies reflected roots; retain the side witness. |
| [E8 to H4](H4-FOLD.md) | The linear map has two shells; subsequent normalization merges pairs, and the shell bit distinguishes them. |
| [Deterministic broadcast projection](BROADCAST-PROJECTION.md) | Preserve both receiver readings while an unobserved bit is dropped. |

## Iterated and conditional transport

| Example | What connects successive steps |
| --- | --- |
| [Finite nested replay](tools/proof-view/LAYER-EVIDENCE.md) | Same final reading is not the same witnessed path. |
| [24-cell overlap](24-CELL-OVERLAP.md) and [chain recovery](24-CELL-RECOVERY.md) | Tagged original facet charts and local hinge maps; the checked overlap is not every unfolded point. |
| [Collatz finite itinerary](reports/affine/iterated-transport/collatz/README.md) | Parity gates each affine branch; the common offset cancels and the branch bit recovers the input. The convergence conjecture is open. |
| [Ramanujan cubic fold, recurrence and successive terms](RAMANUJAN.md) | Retain coefficients, previous term and divisibility or nonzero-factor witness. |
| [Finite broadcast repair](BROADCAST-FINITE-REPAIR.md) and [round and resume](BROADCAST-FINITE-ROUND.md) | Exact decoded prefix, unresolved suffix and original packet positions. |

## Incidence, intersection and bounded configurations

- [Cage families by affine operation](CAGE-FAMILIES.md) distinguishes construction, graph reachability, complete enumeration and chemical realization.
- [Left to Solve problem map](reports/left-to-solve/PROBLEMS.md) groups reviewed incidence and configuration questions by what moves; different requested conclusions stay separate.

## Additive relations and spectral counts

- [Cap-set spectrum proof map](proofs/CAP-SET.md): equal-difference fibers, translated pieces and Fourier bounds on one retained pool. The full original proof remains a separate obligation.

## Additional structure

- [Hurwitz shell inversion](RADIAL-INVERSION.md): one shell has a fixed scaling rule; across shells inversion is not affine. The direction witness recovers what a radius-only reading loses.
- [Ramanujan formula studies](RAMANUJAN.md): preserve the exact correspondence between coefficient and index; analytic identities have a separate proof gate.
- [Metric and other mixed-structure problems](proofs/LEFT-TO-SOLVE.md): affine maps need not preserve norms, angles or volumes.

## Subject routes

These routes are retained for readers approaching the mathematics from a particular domain. They do not define the primary proof lanes.

### The basic checks

[Translation and change of coordinates](#translation-and-change-of-coordinates) · [Projection and recovery](#projection-fibers-and-residues) · [Discrete balls](BALL-GRAPH.md).

### Cage models

[All cage families, including theoretical models](CAGE-FAMILIES.md), with the five existing checks separated from proposed constructions.

### Root systems and unfolding

[E8](E8-FOLD.md) · [H4](H4-FOLD.md) · [24-cell overlap](24-CELL-OVERLAP.md) · [24-cell chain](24-CELL-RECOVERY.md) · [Hurwitz shell](RADIAL-INVERSION.md).

### Broadcast channels

The comparison first distinguishes deterministic readings, then the probability law, then the feedback rule and finite replay.

1. [Deterministic projection](BROADCAST-PROJECTION.md).
2. [Shared erasure](BROADCAST-ERASURE-PROJECTION.md).
3. [Shared versus independent erasures](BROADCAST-ERASURE-COUPLING.md).
4. [Public feedback](BROADCAST-ERASURE-FEEDBACK.md).
5. [Symmetric feedback family](BROADCAST-FEEDBACK-FAMILY.md).
6. [Finite repair](BROADCAST-FINITE-REPAIR.md).
7. [Finite round and resume](BROADCAST-FINITE-ROUND.md).

Lean checks the stated finite, algebraic or code-transfer statements. The reports give separate arguments for asymptotic capacity; this is not a general capacity algorithm.

### Formula studies

[Ramanujan](RAMANUJAN.md) retains the original mathematical formulas and a separate declaration register.

### External problem intake

[Left to Solve](reports/left-to-solve/README.md) keeps original statements, checked work and remaining obligations together.

[Proofs by affine shape](proofs/README.md) · [Verification record](VERIFICATION.md) · [Architecture](ARCHITECTURE.md) · [Repository overview](README.md)
