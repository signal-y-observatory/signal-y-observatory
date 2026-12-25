# Distinctions — what is preserved when a distinction moves

[Return to Signal Y](README.md) · [Distinctions source](https://github.com/sibarum/cott-lean/tree/51dad552dcc7aac188e2be00ad54a2771b06c104/Distinctions) · [Complete declaration register](reports/distinctions/DECLARATIONS.md)

## Mathematical correspondence

Start with the pair and the relationship, not the name of the subject.

$$B-A=r.$$

Signal Y asks what remains invariant while a referent moves, and what witness is needed to recover its original source. Distinctions starts from binary openings, two ways of closing, and the exact information retained or lost in a reading. Its source distinguishes graphs, value-labelled perspectives, operation choices and retained algebraic cancellation. Those are not interchangeable.

This is an independent comparison rather than a claim that one theory subsumes the other.

| Pinned source | Revision |
| --- | --- |
| Signal Y | [1e981580c38ea6cfcf0953b09256ed5212b195bb](https://github.com/signal-y-observatory/signal-y-observatory/tree/1e981580c38ea6cfcf0953b09256ed5212b195bb) |
| Cott-Lean / Distinctions | [51dad552dcc7aac188e2be00ad54a2771b06c104](https://github.com/sibarum/cott-lean/tree/51dad552dcc7aac188e2be00ad54a2771b06c104) |

| Account | Scope / evidence |
| --- | --- |
| Source intake | All 39 modules imported by upstream Distinctions.lean; 586 explicit theorem/lemma headers, linked in [the register](reports/distinctions/DECLARATIONS.md). |
| Signal Y bridge | 46 declarations checked with Lean 4.36.0 and `--trust=0`; [proofs](DistinctionsIntake.lean), [axiom log](reports/distinctions/SIGNALY-CHECK.log). Standard axioms only; no sorryAx or generated native-computation axioms reported. |
| Direct upstream replay | [Source](CottDistinctionsReplay.lean); separate upstream Lean 4.33.0 / Mathlib v4.33.0. Full upstream build succeeded: 3,295 jobs; [build log](reports/distinctions/UPSTREAM-BUILD.log). 30 bridge and replay declarations checked with `--trust=0`; [replay log](reports/distinctions/COTT-REPLAY.log). |
| Environment axiom audit | 1,656 imported theorem constants (including generated theorems) audited in Lean: 0 nonstandard axiom dependencies and 0 `sorryAx`; [audit source](CottDistinctionsAxiomAudit.lean), [complete audit](reports/distinctions/COTT-AXIOM-AUDIT.log). |
| Integrated Signal Y build / Rust | Not re-run; there is no claim of integrated Lean/Rust refinement or benchmark speed. |

## 1. Lock the difference and recover what cancelled

Over the integers use the pair `(A, B)`, with signed displacement `r = B-A`. The coordinate map `(A,B) ↦ (A,r)` has inverse `(a,r) ↦ (a,a+r)`. All integer pairs with the same difference belong to one common-translation orbit.

Distinctions' [Residue.lean](https://github.com/sibarum/cott-lean/blob/51dad552dcc7aac188e2be00ad54a2771b06c104/Distinctions/Residue.lean) uses a different recovery coordinate, `m = min(A,B)` for natural-number endpoints. Its `Diff.kept` takes the difference in the opposite sign convention; reversing that sign gives

$$ (A,B) \longmapsto (r,m),\qquad A=m+\max(-r,0),\quad B=m+\max(r,0). $$

| A | B | r = B−A | m = min(A,B) |
| ---: | ---: | ---: | ---: |
| 1 | 4 | 3 | 1 |
| 2 | 5 | 3 | 2 |
| 3 | 6 | 3 | 3 |
| 4 | 1 | −3 | 1 |

Common shifts by a nonnegative amount move `m` by that amount while leaving `r` fixed. The two coordinates recover the original **ordered** pair. This is not modular reduction, and does not recover the path that produced the pair.

```mermaid
flowchart LR
  A["Ordered pair (A,B)"] --> B["r = B−A"]
  A --> M["m = min(A,B)"]
  B --> R["Exact inverse"]
  M --> R
  R --> E["Original ordered pair"]
```

Checked: `gap_shift`, `anchor_roundtrip`, `read_roundtrip`, `same_gap_iff_shift`, `cancellation_roundtrip`, `cancellation_inverse`, `cancellation_injective`, `cancellation_compatible`.

Directly checked against the upstream definitions: `direct_difference_recovery`, `direct_difference_shift`, `direct_quotient_recovery`, `direct_sameClosing_translation`, `direct_sameClosing_rate`. In particular, `SameClosing` for integer addition is equivalent to common-translation equivalence; for rational multiplication with nonzero denominators it is equivalent to equality of rates.

Upstream analogues: `Diff.kept`, `Quot.kept`, `Quot.ext`. Quotient residues retain the scalar cancelled from numerator/denominator; division requires nonzero denominator and is not the same additive orbit.

## 2. Open an unordered pair; distinguish its orientation

Distinctions' [Core.lean](https://github.com/sibarum/cott-lean/blob/51dad552dcc7aac188e2be00ad54a2771b06c104/Distinctions/Core.lean) uses the relation

$$a+b=s,\qquad ab=p.$$

Over a field, the two closings determine an unordered pair when a solution exists. Exchanging the two entries leaves both closings fixed. The original ordered source is therefore not generally recoverable from these readings.

Signal Y instead supplements the sum with the signed contrast `r=b-a`. Over the integers:

$$2a=s-r,\quad 2b=s+r.$$

There is an integer pair precisely when `s ≡ r (mod 2)`. This is an exact lattice admission condition, not a choice of one of two arbitrary roots.

Checked: `closing_swap`, `closing_not_injective`, `oriented_injective`, `orientation_recovers`, `oriented_lattice_exact`. The direct replay also proves field-specific ordered recovery over the rationals using `opening_settled` and the signed contrast (`direct_opening_with_orientation`), with the discriminant identity `(b−a)² = s²−4p` (`direct_closing_discriminant`).

## 3. A perspective collapses a fiber, not the referent

In [Meaningful.lean](https://github.com/sibarum/cott-lean/blob/51dad552dcc7aac188e2be00ad54a2771b06c104/Distinctions/Meaningful.lean), every distinct pair of nodes must be separated by some perspective. In [Standing.lean](https://github.com/sibarum/cott-lean/blob/51dad552dcc7aac188e2be00ad54a2771b06c104/Distinctions/Standing.lean), observational indistinguishability means a graph automorphism fixes the observer and moves one node to the other. These are different models of perspective.

For a family of readings `P_i : X → V`, pairwise separation is equivalent to injectivity of their joint map.

$$x\ne y\Rightarrow\exists i,\ P_i(x)\ne P_i(y).$$

$$F(x)=(P_i(x))_i.$$

```mermaid
flowchart LR
  X["Exact referent x"] --> P["Perspective P"]
  X --> Q["Perspective Q"]
  P --> F["Joint readings"]
  Q --> F
  F --> W["Recover x only if injective"]
```

A fact is observable precisely when it is constant on every fiber of the reading. The bank example is a useful application: the sum-zero ledger determines the total on the other accounts, but cannot identify an individual payer. The exchange example pairs the amount of a positive trade with its rate; their joint map recovers both quantities, whereas each alone omits something.

Checked: `knows_identity_iff`, `knows_factor`, `knows_collision`, `knows_all_of_injective`, `separates_iff_joint_injective`, `joint_two_observations`, `fan_joint`, `fan_single_collides`.

## 4. Relational composition: keep the same intermediate witness

In [Wires.lean](https://github.com/sibarum/cott-lean/blob/51dad552dcc7aac188e2be00ad54a2771b06c104/Distinctions/Wires.lean), a sequential wiring is defined by an existential intermediate value. [Pairs.lean](https://github.com/sibarum/cott-lean/blob/51dad552dcc7aac188e2be00ad54a2771b06c104/Distinctions/Pairs.lean) extends this to relational nodes and diagram transport under compatible maps. Signal Y's own [RelationalTransport.lean](SignalY/RelationalTransport.lean) defines the image of a relation under endpoint maps. Its [Audit.lean](Audit.lean) addresses the injectivity boundary for relational composition.

If distinct intermediate sources become equal under projection, two locally valid arrows can appear to join even when no shared exact intermediate exists.

```mermaid
flowchart LR
  A["a"] --> B["b₁"]
  C["b₂"] --> D["c"]
  B --> X["same projected x"]
  C --> X
  X -. "not an exact join" .-> Q["a to c?"]
```

Checked: `transport_joint_recovery`, `transport_middle_recovery`, `collapsed_middle_false_join`. The proof imports Signal Y's actual relation-lift definition rather than duplicating it. In the upstream replay, `direct_wiring_composition`, `direct_wiring_reverse`, `direct_path_handoff`, `direct_carries_diagram` and `direct_push_diagram` retain exact intermediate values. A bijective carrying map gives an equivalence of runs; a carrying map alone supports only the stated forward transport.

## 5. Reachability is not admission

Distinctions' `Reach` constructs values from the allowed operations; a completion requires a unique solution, while an opening can provide either member of the determined unordered pair. Signal Y's [discrete balls](BALL-GRAPH.md) bound a set of exact anchors by allowed steps and budget.

| Starting anchor | Exact word | Endpoint | mod 3 |
| ---: | --- | ---: | ---: |
| 0 | +1,+1 | 2 | 2 |
| 0 | −1 | −1 | 2 |
| 0 | +1,−1 | 0 | 0 |
| 0 | empty | 0 | 0 |

The two residue-2 endpoints are not the same point; the two zero endpoints do not come from the same path. A witnessed admission binds the original word, budget, permitted steps, locked difference and reading.

Checked: `admission_exact`, `reachable_translation`, `displacement_append`, `witnessed_append`, `path_alias`, `residue_alias`, `both_possible_not_same`.

In [Loops.lean](https://github.com/sibarum/cott-lean/blob/51dad552dcc7aac188e2be00ad54a2771b06c104/Distinctions/Loops.lean), the composite rational map has a cleared fixed-point equation with a solution that cannot follow the original loop because the first step divides by zero. This is a strong example of why a reduced endpoint condition does not prove an admissible path.

Checked bounded analogue: `cleared_root_not_admitted`. Direct replay: `direct_blocked_root` checks `Way.blocked` with the actual rational path; `direct_spiral_alias` separates projected direction from the exact turn count, and `direct_chain_translation` checks the six-step periodicity for integer addition chains.

## 6. When a law fails, retain its missing witness

[Undrawn.lean](https://github.com/sibarum/cott-lean/blob/51dad552dcc7aac188e2be00ad54a2771b06c104/Distinctions/Undrawn.lean) and [Laws.lean](https://github.com/sibarum/cott-lean/blob/51dad552dcc7aac188e2be00ad54a2771b06c104/Distinctions/Laws.lean) retain a discrepancy between a proposed value and the value established by the operations. The correction target is not a proof that the original closing was valid.

For addition, the unique correction from `got` to `target` is `target−got`. Multiplicative completion at zero need not be unique.

Two differently grouped subtraction routes end at a gap of `2c`:

$$[a-(b-c)]-[(a-b)-c]=2c.$$

Checked: `missing_completion`, `mismatch_zero_iff`, `subtraction_grouping_gap`, `subtraction_order_gap`, `addition_completion`, `zero_product_unsettled`.

## 7. Memory and erasure are additional structure

[Erasing.lean](https://github.com/sibarum/cott-lean/blob/51dad552dcc7aac188e2be00ad54a2771b06c104/Distinctions/Erasing.lean), [ZeroPower.lean](https://github.com/sibarum/cott-lean/blob/51dad552dcc7aac188e2be00ad54a2771b06c104/Distinctions/ZeroPower.lean) and [Memory.lean](https://github.com/sibarum/cott-lean/blob/51dad552dcc7aac188e2be00ad54a2771b06c104/Distinctions/Memory.lean) use formal graded carriers to retain information erased by ordinary evaluation. In the Laurent-series memory model, special closing can retain a cancelled coefficient, and grouping changes what is remembered. It is a different operation from ordinary addition.

| Reading | What it observes | What must still be retained |
| --- | --- | --- |
| Ordinary value | A numerical result | Syntax, cancellation history, source identity |
| Cancellation residue | Cancelled factor / common amount | Operation and carrier; maybe further ancestry |
| Graded memory | Retained cancellation levels | Full expression or traversal identity if needed |
| Modular residue | A congruence class | Exact source or a distinguishing extra reading |

A retained zero in one of these formal carriers is not a proof that ordinary division by zero is defined. Nor does a reversible operation given one side provide a universal inverse without that side.

Directly checked: `direct_counted_zero_injective`, `direct_bare_zero_loses_source`, `direct_memory_value`, `direct_memory_given_side`, `direct_memory_grouping`, `direct_memory_grouping_distinct`. In particular, two groupings of (1, −1, 2) have ordinary value 2, but only the first retains a level-1 coefficient of 1. The actual memory states are unequal.

Open Signal Y gate: integrate graded memory as an explicitly typed witness carrier, with proof of preservation under the chosen operations; do not replace the existing residue cylinder.

## 8. Full source intake by affine shape

The following routes cover every module in the pinned aggregate. They are proposed families of reuse, not claims that every theorem has already been transported. The exact theorem occurrences are retained individually in the [declaration register](reports/distinctions/DECLARATIONS.md). Modules requiring algebraic or analytic structures remain in their original carriers.

### Observation and symmetry

| Source | Proof headers | Original mathematical structure | Signal Y route and boundary |
| --- | ---: | --- | --- |
| [Graph.lean](https://github.com/sibarum/cott-lean/blob/51dad552dcc7aac188e2be00ad54a2771b06c104/Distinctions/Graph.lean) | 8 | A bare binary partition has two operations with minimal laws; swapping operation names or side order preserves consistency. | Keep operation-tag and node identity separate; map labelled readings to a joint observation, not to a universal affine carrier. |
| [Foundation.lean](https://github.com/sibarum/cott-lean/blob/51dad552dcc7aac188e2be00ad54a2771b06c104/Distinctions/Foundation.lean) | 12 | Side-dependent labels close to two neutral elements; a value pair is a stronger special case. | Two cancellation relations are separate from a signed displacement. Check nondegeneracy and operation meaning. |
| [Models.lean](https://github.com/sibarum/cott-lean/blob/51dad552dcc7aac188e2be00ad54a2771b06c104/Distinctions/Models.lean) | 12 | A four-value clock refutes the square law; ring assumptions yield it; Gaussian integers give a model. | Countermodels must survive the intake. Do not substitute the ring model for the general Reading. |
| [Shared.lean](https://github.com/sibarum/cott-lean/blob/51dad552dcc7aac188e2be00ad54a2771b06c104/Distinctions/Shared.lean) | 11 | Shared unordered openings constrain their reading; three shared nodes force a collision. | Treat each perspective as a map from exact nodes to values; keep all fibers and distinguish operation selection. |
| [Meaningful.lean](https://github.com/sibarum/cott-lean/blob/51dad552dcc7aac188e2be00ad54a2771b06c104/Distinctions/Meaningful.lean) | 3 | All perspectives jointly separate nodes although no single view of a fan is injective. | Joint injectivity is equivalent to pairwise separation; exact transport follows only from the combined map. |
| [Standing.lean](https://github.com/sibarum/cott-lean/blob/51dad552dcc7aac188e2be00ad54a2771b06c104/Distinctions/Standing.lean) | 10 | Graph automorphism fixing the observer defines indistinguishability. | Stabilizer orbits give a precise quotient. A fixed observer is distinguished; arbitrary graph automorphisms need not be affine. |
| [Bank.lean](https://github.com/sibarum/cott-lean/blob/51dad552dcc7aac188e2be00ad54a2771b06c104/Distinctions/Bank.lean) | 6 | A sum-zero transaction gives a local reading that determines the rest in aggregate but not the payer. | A conserved linear relation with a noninjective observation. Fiber-constant facts are knowable; transaction identity is not. |
| [Exchange.lean](https://github.com/sibarum/cott-lean/blob/51dad552dcc7aac188e2be00ad54a2771b06c104/Distinctions/Exchange.lean) | 10 | Amount and rate jointly determine a positive rational trade; either alone loses information. | Two channels give a left inverse with nonzero denominator. Scaling affects amount and leaves rate fixed. |
| [Sides.lean](https://github.com/sibarum/cott-lean/blob/51dad552dcc7aac188e2be00ad54a2771b06c104/Distinctions/Sides.lean) | 5 | Different labels per operation allow integer foundations without a common value pair. | Retain the side and the reading label; do not treat matching labels as matching nodes. |

### Constructive arithmetic

| Source | Proof headers | Original mathematical structure | Signal Y route and boundary |
| --- | ---: | --- | --- |
| [Naturals.lean](https://github.com/sibarum/cott-lean/blob/51dad552dcc7aac188e2be00ad54a2771b06c104/Distinctions/Naturals.lean) | 30 | Finite round graphs model Peano counting; grafting and copying give addition/multiplication. | Generate a counted carrier and separate graph encoding from arithmetic; copying is an additional rule, not forced by graph alone. |
| [TwoSided.lean](https://github.com/sibarum/cott-lean/blob/51dad552dcc7aac188e2be00ad54a2771b06c104/Distinctions/TwoSided.lean) | 20 | Crossed equality yields the difference quotient and the ratio quotient. | The additive quotient is common-translation equivalence after integer embedding; multiplicative equivalence needs nonzero factors and a distinct scale witness. |
| [Rationals.lean](https://github.com/sibarum/cott-lean/blob/51dad552dcc7aac188e2be00ad54a2771b06c104/Distinctions/Rationals.lean) | 5 | A constructed rational field matches ordinary rationals; pooled trades retain sizes. | Field equivalence is stronger than a value match. Size is an extra recovery coordinate, not recoverable from rate alone. |
| [Core.lean](https://github.com/sibarum/cott-lean/blob/51dad552dcc7aac188e2be00ad54a2771b06c104/Distinctions/Core.lean) | 24 | Closing, unique completing and opening define generated sets; field models reach naturals, integers, rationals and roots. | Distinguish existential reachability from unique completion, and unordered recovery from ordered source. Field and characteristic hypotheses travel. |

### Relational execution

| Source | Proof headers | Original mathematical structure | Signal Y route and boundary |
| --- | ---: | --- | --- |
| [Wires.lean](https://github.com/sibarum/cott-lean/blob/51dad552dcc7aac188e2be00ad54a2771b06c104/Distinctions/Wires.lean) | 22 | A wiring is a typed relation; sequential wiring existentially joins through one actual intermediate value. | Direct relation composition and reversal. Projected intermediate equality is insufficient without injectivity or an exact shared witness. |
| [Steps.lean](https://github.com/sibarum/cott-lean/blob/51dad552dcc7aac188e2be00ad54a2771b06c104/Distinctions/Steps.lean) | 5 | Induction holds along reversible generated group actions; linking on integers can be reduced to one step. | Separate orbit closure from the bounded discrete ball and the exact word. Reuse local invariant proofs only along admissible moves. |
| [Pairs.lean](https://github.com/sibarum/cott-lean/blob/51dad552dcc7aac188e2be00ad54a2771b06c104/Distinctions/Pairs.lean) | 44 | Bijective maps that carry node relations carry entire diagrams; pushing forward is weaker. | Closest direct analogue of relational transport. Check direction, surjectivity and each node rule. Nonbijective images need fiber witnesses. |
| [Undrawn.lean](https://github.com/sibarum/cott-lean/blob/51dad552dcc7aac188e2be00ad54a2771b06c104/Distinctions/Undrawn.lean) | 15 | Split a failed closing into a proposed value and missing correction; additive completion works, multiplication can fail. | A mismatch is an exact bounded subproblem, not a proof of original goal. Retain target and observed value independently. |
| [Loops.lean](https://github.com/sibarum/cott-lean/blob/51dad552dcc7aac188e2be00ad54a2771b06c104/Distinctions/Loops.lean) | 32 | Sequential rational moves compose into a fractional linear map; a cleared equation can admit a root blocked by division by zero. | A compressed endpoint equation is necessary, not a route. Retain original guard and intermediate path receipts. |
| [Laws.lean](https://github.com/sibarum/cott-lean/blob/51dad552dcc7aac188e2be00ad54a2771b06c104/Distinctions/Laws.lean) | 7 | Expressions form a route graph; an extra law asserts equal endpoint values; subtraction exposes mismatch. | Equal evaluation does not identify routes. Check correction zero; retain both expression histories. |

### Recovery and memory

| Source | Proof headers | Original mathematical structure | Signal Y route and boundary |
| --- | ---: | --- | --- |
| [Residue.lean](https://github.com/sibarum/cott-lean/blob/51dad552dcc7aac188e2be00ad54a2771b06c104/Distinctions/Residue.lean) | 22 | Unreduced differences and fractions admit bijective value-and-cancellation encodings. | For nonnegative ordered pairs, signed gap plus minimum is a complete coordinate. Compare with anchor+gap; distinguish modular residue. |
| [ZeroPower.lean](https://github.com/sibarum/cott-lean/blob/51dad552dcc7aac188e2be00ad54a2771b06c104/Distinctions/ZeroPower.lean) | 20 | Bare zero powers forget; graded formal counts plus residue recover the written pair. | Treat counted zero as a new formal carrier. Never use it to infer ordinary division by zero. |
| [Erasing.lean](https://github.com/sibarum/cott-lean/blob/51dad552dcc7aac188e2be00ad54a2771b06c104/Distinctions/Erasing.lean) | 30 | A polynomial over written differences stores erasures at levels; zero has value zero but is not invertible. | Separate value projection from the graded source and record cancellation; original evaluation remains ordinary integer arithmetic. |
| [Memory.lean](https://github.com/sibarum/cott-lean/blob/51dad552dcc7aac188e2be00ad54a2771b06c104/Distinctions/Memory.lean) | 23 | A Laurent-series model of cancellation has side-conditioned undo; grouping can change memory, not the value. | Preserve order and grouping; ordinary value equality does not prove history equality. No universal cancellation or expression-tree recovery. |

### Recurrences and finite geometry

| Source | Proof headers | Original mathematical structure | Signal Y route and boundary |
| --- | ---: | --- | --- |
| [Grids.lean](https://github.com/sibarum/cott-lean/blob/51dad552dcc7aac188e2be00ad54a2771b06c104/Distinctions/Grids.lean) | 8 | Uniform neighbor relations have periodic chains and constraints on crossed grids. | Transport recurrence with explicit starting state, lattice axes and operation choices; affine finite orbits are only a subcase. |
| [Flip.lean](https://github.com/sibarum/cott-lean/blob/51dad552dcc7aac188e2be00ad54a2771b06c104/Distinctions/Flip.lean) | 3 | Exchanging the two operations works for some structures but fails in nontrivial rings. | Check conjugacy/equivalence before reuse. A swapped operation label is not automatically the same relation. |
| [Choices.lean](https://github.com/sibarum/cott-lean/blob/51dad552dcc7aac188e2be00ad54a2771b06c104/Distinctions/Choices.lean) | 8 | A uniform operation assignment differs from position-wise choices; loose grids have nontrivial strips. | Operation choice is part of exact membership; changing choices changes the problem. Do not generalize script counts. |
| [Spiral.lean](https://github.com/sibarum/cott-lean/blob/51dad552dcc7aac188e2be00ad54a2771b06c104/Distinctions/Spiral.lean) | 28 | Unreduced complex pairs encode turns; direction repeats but the power retains its turn count. | A quotient by positive scaling and a turn-count witness. Compare with residue and path aliasing; not all directions are on the orbit. |

### Additional algebra and geometry

| Source | Proof headers | Original mathematical structure | Signal Y route and boundary |
| --- | ---: | --- | --- |
| [Openings.lean](https://github.com/sibarum/cott-lean/blob/51dad552dcc7aac188e2be00ad54a2771b06c104/Distinctions/Openings.lean) | 10 | Quadratic opening recipes use sum and product; finite lists classify candidate recipes. | Use sum/product and signed contrast subject to the carrier; quadratic extension and classification hypotheses are additional. |
| [Couplings.lean](https://github.com/sibarum/cott-lean/blob/51dad552dcc7aac188e2be00ad54a2771b06c104/Distinctions/Couplings.lean) | 11 | Coupled generators need not commute; finite recipes give quaternion, matrix and degenerate cases. | Retain generator order and commutator; noncommutative product is not a general affine translation. |
| [NullPair.lean](https://github.com/sibarum/cott-lean/blob/51dad552dcc7aac188e2be00ad54a2771b06c104/Distinctions/NullPair.lean) | 7 | A pair with nilpotence and anticommutator one realizes integer sum/product recipes. | Witness a concrete noncommutative algebra embedding; do not infer all openings from a two-point affine lock. |
| [Squares.lean](https://github.com/sibarum/cott-lean/blob/51dad552dcc7aac188e2be00ad54a2771b06c104/Distinctions/Squares.lean) | 7 | Commuting squares close; coupled half turns can return only up to sign. | Separate projected orientation from exact group element; keep loop class and order. |
| [MagicSquare.lean](https://github.com/sibarum/cott-lean/blob/51dad552dcc7aac188e2be00ad54a2771b06c104/Distinctions/MagicSquare.lean) | 4 | Rows and columns commute locally, yet no simultaneous scalar values satisfy their product constraints. | Global compatibility is an additional gate; local readout success does not certify a joint global assignment. |
| [Minkowski.lean](https://github.com/sibarum/cott-lean/blob/51dad552dcc7aac188e2be00ad54a2771b06c104/Distinctions/Minkowski.lean) | 23 | Biquaternion event subspace, mirror and scaled quadratic form are checked in a specified algebra. | Carry quadratic form and mirror conditions; affine transport alone does not establish Lorentz physics. |

### Additional analytic structure

| Source | Proof headers | Original mathematical structure | Signal Y route and boundary |
| --- | ---: | --- | --- |
| [Logs.lean](https://github.com/sibarum/cott-lean/blob/51dad552dcc7aac188e2be00ad54a2771b06c104/Distinctions/Logs.lean) | 21 | A single wiring run additively or multiplicatively gives logarithmic rows with gaps and density. | Retain base, graph and domain; exact row existence differs from dense approximation. |
| [Trunk.lean](https://github.com/sibarum/cott-lean/blob/51dad552dcc7aac188e2be00ad54a2771b06c104/Distinctions/Trunk.lean) | 8 | Positive integer bases share a branch when powers of one base; first-base classification. | Primitive-base normalization plus exponent is a source-recovery problem. Requires number-theoretic and positivity assumptions. |
| [Order.lean](https://github.com/sibarum/cott-lean/blob/51dad552dcc7aac188e2be00ad54a2771b06c104/Distinctions/Order.lean) | 5 | Exact comparison of positive powers through integer counting; real and complex completion differ. | Track order/positivity hypotheses and original powers. No generic affine order preservation. |
| [Mirror.lean](https://github.com/sibarum/cott-lean/blob/51dad552dcc7aac188e2be00ad54a2771b06c104/Distinctions/Mirror.lean) | 25 | Sum and specially chosen mirror construct multiplication; scaling restrictions and unit matter. | Relation transfer requires the mirror map and its domain. No universal derivation of multiplication from arbitrary affine sums. |
| [Powers.lean](https://github.com/sibarum/cott-lean/blob/51dad552dcc7aac188e2be00ad54a2771b06c104/Distinctions/Powers.lean) | 23 | Actions by numbers on values unify structures; powers are ordered and base identification has constraints. | Nonlinear action transport demands a specified base, law and domain; cannot commute or reassociate without a proof. |
| [PowerNode.lean](https://github.com/sibarum/cott-lean/blob/51dad552dcc7aac188e2be00ad54a2771b06c104/Distinctions/PowerNode.lean) | 19 | Power relation has two different completion directions with positivity/nondegeneracy guards. | Use distinct typed inverse relations; distinguish missing, multiple and unique solutions. Not a universal equation solver. |

## 9. Verification gates and next work

- The verified Signal Y kernel establishes the stated bridge theorems, not every theorem of Distinctions. All direct upstream imports and replay results are separate evidence, at their pinned revision.
- The source register is comprehensive for explicit theorem/lemma headers in the 39 aggregate modules. Hidden generated theorems, instances and definitions are not counted as explicit proof headers. The imported environment audit separately counts 1,656 theorem constants, including generated ones; this is not a second count of handwritten lemmas.
- The 39 module-level routes must not be mistaken for 586 proved mathematical correspondences.
- For each remaining module, retain the actual source theorem's hypotheses, introduce a typed representation map, establish forward and backward transport or give a counterexample, then record the admissible result and any unresolved fiber.
- Prioritize a cross-carrier refinement of `Wiring.runs_carry`, `Way.goes_trip`, the remaining `Residue` embeddings, the exact side-dependent memory operation, and finite orbit/winding witnesses. Noncommutative and analytic operations have their own gates.

### Direct upstream replay index (30)

The following declarations use upstream definitions and lemmas directly, rather than recreating their types. Some are exact replay of upstream statements and some establish new comparisons. They do not count as 30 independent new upstream discoveries.

| Mathematical family | Checked declarations |
| --- | --- |
| Recovery and quotient | `direct_difference_recovery`, `direct_difference_shift`, `direct_quotient_recovery`, `direct_sameClosing_translation`, `direct_sameClosing_rate` |
| Observation and global compatibility | `direct_perspectives`, `direct_fan_joint`, `direct_fan_single`, `direct_standpoint`, `direct_account_fiber`, `direct_trade_joint`, `direct_no_global_reading` |
| Oriented opening | `direct_opening_with_orientation`, `direct_closing_discriminant` |
| Wiring transport | `direct_wiring_composition`, `direct_wiring_reverse`, `direct_path_handoff`, `direct_carries_diagram`, `direct_push_diagram` |
| Path and recurrence | `direct_blocked_root`, `direct_spiral_alias`, `direct_chain_translation` |
| Erasure and memory | `direct_counted_zero_injective`, `direct_bare_zero_loses_source`, `direct_memory_value`, `direct_memory_given_side`, `direct_memory_grouping`, `direct_memory_grouping_distinct` |
| Analytic completion | `direct_root_unique`, `direct_log_unique` |

## Replay

Signal Y: from the repository root, with its pinned Lean toolchain; use an isolated build directory.

```powershell
$build = Join-Path (Get-Location) '.lake/distinctions-standalone'
New-Item -Force -ItemType Directory "$build/SignalY" | Out-Null
$env:LEAN_PATH = (Resolve-Path $build).Path
lean --trust=0 -o "$build/SignalY/RelationalTransport.olean" SignalY/RelationalTransport.lean
if ($LASTEXITCODE) { throw 'RelationalTransport failed' }
lean --trust=0 -o "$build/DistinctionsIntake.olean" DistinctionsIntake.lean
if ($LASTEXITCODE) { throw 'DistinctionsIntake failed' }
```

Upstream, in an independent Cott-Lean checkout pinned to 51dad552dcc7aac188e2be00ad54a2771b06c104:

```powershell
lake exe cache get
lake build Distinctions
if ($LASTEXITCODE) { throw 'Distinctions upstream build failed' }
Copy-Item /absolute/path/to/signal-y/CottDistinctionsReplay.lean .
Copy-Item /absolute/path/to/signal-y/CottDistinctionsAxiomAudit.lean .
lake env lean --trust=0 CottDistinctionsReplay.lean
if ($LASTEXITCODE) { throw 'Direct replay failed' }
lake env lean --trust=0 CottDistinctionsAxiomAudit.lean
if ($LASTEXITCODE) { throw 'Axiom audit failed' }
```

**Eventuality:** retain every original distinction through its own checked mathematical correspondence, while leaving nontransferable or insufficiently witnessed claims explicitly open.
