# Affine Mapper.

[Enter.](https://signal-y-observatory.github.io/signal-y-observatory/)

**Map the entire space first.**

Start with what moves and what stays fixed. If ten problems differ only in the presentation of the same affine relationship, they do not require ten independent derivations. Map the shared relationship, prove it once, then recover each original problem through its own conditions and witnesses. Work on what differs.

The same mathematics can move between fields. A change of coordinates in geometry, a change of reference frame in mechanics, and a change of representation in computation can use the same affine operation. A shared construction is not a shared conclusion; carry the conditions of each problem with it.

Use language to state a problem, propose a move, or ask what evidence is missing. The harness does not choose the move. It determines what can enter the verified record.

Name the result under construction. Lean checks each proposed move against the rules written for that problem. A move enters the verified record only when it preserves or explicitly transports the original affine relation, the exact step has a witness, and the residue is compatible with the original construction. Retain the alternatives that still fit after projection. When the evidence stops, the checked record stops.

## Example

Let $B - A = 2$ with $A = -1$ and $B = 1$. Translate both points by $-4$. The new pair is $(-5, -3)$. The signed difference remains $2$. Both points moved. The relation did not.

For any common translation $t$, the same proof applies: $(B+t)-(A+t)=B-A$. There is no need to prove an identical relationship for every pair of coordinates. [Verify the shared operation once](SignalY/AffineTranslationMovement.lean) and check that each new instance satisfies its hypotheses.

A correct proof about a pair whose difference is $3$ is still correct mathematics. It does not answer this question. When two paths produce the same reading, the reading alone does not identify which path was taken.

## Why affine work is faster

The advantage is not that the computer can subtract faster. It is that fewer different problems need to be solved.

An affine map has the form $f(x)=Mx+t$. Its linear part carries the displacement $r=B-A$ to $Mr$; the common offset disappears. It also carries every affine combination of points, with coefficients summing to one, to the same combination of their images. These two facts let us recognize repeated work under different coordinates, labels, origins and representations.

Three examples make the difference explicit.

### 1. Remove the origin from the search

Take all ordered pairs of points in the nine-point ternary plane. There are 81 pairs. If the question is unchanged by translating both points together, translate the first point to zero. The second is now exactly $B-A$. There are only nine distinct displacements to consider, each representing nine original pairs.

| Ternary dimension | Ordered pairs | Relative displacements |
| ---: | ---: | ---: |
| 2 | 81 | 9 |
| 3 | 729 | 27 |
| 4 | 6,561 | 81 |
| n | 3^(2n) | 3^n |

For a translation-invariant question, solve the nine relative cases instead of 81 absolute cases in dimension two; then recover the original pair from its anchor and displacement. The saving grows with dimension. This is an exact reduction in the number of cases, not a measured runtime comparison. If the question also fixes an absolute boundary, that boundary must travel with the translation.

[Locked affine transport](SignalY/AffineTranslationMovement.lean) · [Ternary carriers and discrete balls](BALL-GRAPH.md)

### 2. Solve in one frame, recover every other frame

A triangle with three noncollinear points can be moved by an invertible affine map to the reference triangle with corners (0,0), (1,0), (0,1). If the problem is about a midpoint, convex membership, collinearity or an area *ratio*, work on this single reference triangle. Carry the resulting witnesses back through the inverse map.

This is why the same calculation is useful in geometry, computer graphics, mesh construction, CAD, surveying and engineering. A midpoint is formed with two coefficients of one-half regardless of where the endpoints sit. A change of basis multiplies both areas in a ratio by the same absolute determinant. You do not need new midpoint or area-ratio mathematics each time the triangle changes. Angles and lengths may change, so a metric problem still needs its metric conditions.

[Affine combinations and lattice area ratios](proofs/README.md#affine-combinations-and-new-sites) · [Lattice volume and barycentric recovery](reports/left-to-solve/problems/entries/c/3/counting-lattice-polytopes-by-volume--30bb25bf90cd/README.md)

### 3. Separate what can be observed from what cannot

Suppose an observation gives the total $s=x+y$. The pairs (2,1) and (1,2) both give 3. Listing more matching pairs does not identify the original pair. All the ambiguity is in one direction: one component can increase as the other decreases.

Add a second reading $w=x-2y$. The original coordinates are recovered by $x=(2s+w)/3$ and $y=(s-w)/3$. For integer coordinates, the exact residue condition is $s$ congruent to $w$ modulo 3. The two readings distinguish (2,1) from (1,2).

The same construction applies to sensor fusion, imaging, signal processing, composition measurements and data recovery wherever the readings have that linear model. Instead of searching each possible source again, determine the fiber of the reading once, keep the missing witness, and invert the same map whenever its conditions hold.

<details>
<summary>One relationship carried through multiple fields</summary>

The original sites A=(2,1) and B=(1,2) have displacement r=(−1,1). Their total reading s=3 is identical, but their contrast readings w=0 and w=−3 distinguish them. The same inverse and residue condition recover the original sites in each of these applications when the data obey that model.

| Application | What the two readings recover |
| --- | --- |
| Geometry and linear algebra | Two coordinates and their directed displacement. |
| Physics and engineering | Two calibrated linear sensor readings distinguish sources with equal totals. |
| Chemistry and materials | A total and calibrated contrast distinguish two component amounts. |
| Information theory and imaging | A second observation resolves ambiguity left by the first projection. |
| Statistics and databases | A total and a contrast distinguish records with the same aggregate. |
| Software and verification | The residue gate and inverse recover the original input, not merely its sum. |
| Language and AI | Different explanations may fit one answer; retain the original source, assumptions and evidence. This is an analogy, not a numerical coordinate model of words. |

[Projection boundary](SignalY/ProjectionBoundary.lean) · [Broadcast projection](BROADCAST-PROJECTION.md) · [Cage families](CAGE-FAMILIES.md) · [Working with AI through language](guides/AI-WITH-LANGUAGE.md) · [Agent instruction](SIGNAL-Y.md#agent-instruction)

</details>

[Linear reconstruction](SignalY/AffineLinearReconstruction.lean) · [Exact residue lift](SignalY/ExactResidueLift.lean)

## One operation, many problems

The operation is placed first because it identifies the work that can be shared. Each example below names the repeated work, the affine connection and what remains to be checked.

| Fields and examples | What a case-by-case approach repeats | What can be reused |
| --- | --- | --- |
| Geometry, mechanics, robotics, graphics, surveying | Recalculate relative positions for each choice of origin or coordinate frame. | [Displacement transport](SignalY/AffineTranslationMovement.lean): a common translation cancels; a change of basis carries the difference through its linear part. |
| CAD, molecular geometry, mesh subdivision: [C60](BUCKYBALL.md), [Gaudiene C72](GAUDIENE-PROJECTION.md) | Build new edge sites from scratch for every different polyhedral model. | The same interpolation of parent edges at thirds. Recover the parent edge and fraction; verify each resulting graph's distinctness and incidence separately. |
| Chemistry, crystallography and root systems: [C20](C20-FOLD.md), [Cubene](CUBENE-FOLD.md), [1,7-quadricyclene](QUADRICYCLENE-FOLD.md), [E8](E8-FOLD.md) | Rediscover which points became indistinguishable after every projection. | Retain the projection fiber and side/address witness. C20 has 20 sites and 12 planar readings; Cubene 8 and 4; E8 has 240 roots and 183 folded representatives. The recovery operation transfers; the counts are specific to each original carrier. |
| Communications and sensing: [deterministic broadcast channel](BROADCAST-PROJECTION.md) | Consider all 16 four-bit input symbols even though both receivers together distinguish only eight states. | Factor through the three observed bits. Project and lift arbitrary-length codes with identical receiver readings and errors. The particular channel's sum capacity is three bits per use; this does not solve all broadcast channels. |
| Navigation, planning, graph traversal: [discrete balls](BALL-GRAPH.md), [lattice paths in polytopes](reports/left-to-solve/problems/entries/l/e/lattice-paths-in-polytopes--eaf13208f384/README.md) | Rebuild the reachability problem at every translated starting position or equivalent lattice chart. | Carry the same allowed displacements, original membership and budget. For m feasible sites in a finite graph, a radius m−1 ball recovers its connected component. Lattice changes must carry the step alphabet too. |
| Combinatorics: [finite incidence](reports/left-to-solve/finite-incidence/README.md) | Formalize row/column injectivity, orthogonal Latin squares and affine-plane direction intersections independently. | Regard each as readings of the same cell; two independent readings recover it. The recovery condition transfers, while existence at particular orders and uniform growth remain different problems. |
| Binary geometry: [exact covers](reports/left-to-solve/problems/entries/c/5/covering-all-but-k-points-with-affine-subspaces--5b0fb4f55882/README.md), [half-partitions](reports/left-to-solve/problems/entries/d/7/disjoint-union-of-affine-subspaces-contains-a-la--73b4b9d4d24a/README.md) | Develop separate tests for every finite subset that looks like a flat. | In the binary field, exact cardinality and closure under $a-b+c$ recover an actual flat. Reuse that same gate in covering and merging; two disjoint d-flats merge to a (d+1)-flat exactly when their directions agree. |
| Number theory and lattice geometry: [polytope counting](reports/left-to-solve/problems/entries/c/3/counting-lattice-polytopes-by-volume--30bb25bf90cd/README.md), [minimum-area lattice parallelograms](reports/left-to-solve/problems/entries/l/7/lattice-parallelogram-of-minimal-area-containing--77300c49aaf0/README.md) | Search or count different coordinate presentations of the same integer shape. | Under an integral unimodular affine change, exact lattice membership and normalized volume survive. Count equivalence classes rather than presentations; bounds specific to each question still need their own proof. |
| Root systems and integer polytopes: [24-cell](24-CELL-RECOVERY.md), [centrally symmetric lattice polytope](reports/left-to-solve/problems/entries/p/4/points-of-a-centrally-symmetric-lattice-polytope--4685db3401a3/README.md) | Treat an unfamiliar 32-generator counterexample as an entirely new geometry. | An exact chart identifies 24 existing root sites plus eight midpoint witnesses. Recover the common-parity lattice and reuse the known shell, without pretending the chart is unimodular on the full ambient lattice. |
| Number sequences, algorithms and language-directed agents: [Ramanujan](RAMANUJAN.md), [Collatz finite receipts](reports/affine/iterated-transport/collatz/README.md), [AI conversations](guides/AI-WITH-LANGUAGE.md) | Restart a calculation or conversation when its representation changes or an intermediate step fails. | Compose the actual movements, retain the prior checkpoint, and recover the original referent. This transfers the workflow, not a proof of Collatz convergence or of the AI's understanding. |

Change of variables, symmetry reduction and quotienting are familiar mathematical techniques. The difference here is where the work begins: with the shared structure across the entire intake, rather than discovering a similar argument separately for each problem.

Proving a shared result once and applying it to many instances avoids repeated derivation whenever the hypotheses match. Mapping and recovery also have a cost. Nothing here establishes that affine methods outperform every other algorithm or that all problems are affine. The speed comes from identifying the work that is actually the same.

<a name="apply"></a>

## Fields of application

Start with the whole space. Separate the problems by the relationships they contain rather than the names of their disciplines.

| Field | Areas |
| --- | --- |
| Mathematics | Affine and Euclidean geometry, linear algebra, convex geometry, number theory, combinatorics, graph theory, topology, analysis, probability, statistics, optimization |
| Physical sciences | Classical mechanics, electromagnetism, optics, acoustics, thermodynamics, quantum information, astronomy, geophysics |
| Matter and life | Chemistry, crystallography, molecular geometry, materials science, biophysics, bioinformatics, ecology, systems biology |
| Engineering and space | Robotics, control systems, signal processing, communications, imaging, computer vision, computer graphics, CAD, architecture, surveying, geographic information systems |
| Computation and information | Algorithms, data structures, databases, coding theory, information theory, formal verification, software engineering, machine learning, AI agents, natural language processing |
| Human and social systems | Linguistics, education, philosophy, history, psychology, social networks, economics, econometrics, finance, logistics, decision science |
| Creative work | Visual art, design, photography, music analysis, movement analysis, animation, game design |

These are potential applications. Identify the carrier, operation and preserved relationship in each problem. Additional assumptions stay with the original field.

<a name="transfer"></a>

### How the fields connect

- **Translation and coordinate change:** geometry → physics → robotics → graphics → surveying.
- **Affine combinations and new sites:** convex geometry → optimization → statistical mixtures → molecular geometry → materials and CAD.
- **Projection, fibers and residues:** geometry → optics and sensing → communications → imaging → data and AI.
- **Iterated and conditional transport:** dynamical systems → control → algorithms → software tests → agent workflows.
- **Incidence and intersection:** combinatorics → graph theory → cage models → network analysis → spatial planning.
- **Additive relations and spectral counts:** number theory → combinatorics → Fourier analysis → coding theory → statistics.

The common operation is the part that transfers; the original hypotheses, incidence, intermediate addresses and recovery witnesses must transfer with it. Not every object in these fields is itself affine.

<a name="model"></a>

## How the work moves

1. **Map.** Open the whole problem space. Identify the original referent, shared carrier, starting state and the relationship under construction. Organize common affine structures and the differences between their conditions.
2. **Bound.** Set an eventuality for each problem, with its constraints, preconditions and success conditions (CPS).
3. **Reuse.** Compare against the work already checked. Transfer a proof only when its hypotheses and conclusion match the new problem through an explicit connection.
4. **Orbit.** Work from the last checked position toward the eventuality. A blocked step becomes a smaller bounded problem; return its evidence to the original gate.
5. **Recover.** Keep the verified movement and its source together. Independent problems can proceed in separate lanes without changing one another.

The next problem begins with what the previous one established, not with an empty record. Speed comes from reducing duplicated work, not from relaxing the proof.

<a name="three-readings"></a>

### Three readings of the same movement

| Lattice | Gate |
| --- | --- |
| Affine | What stays fixed? Preserve or explicitly transport the original relationship through changes in representation. |
| Exact subset | What connects the step? Establish actual membership with the witness for that specific movement, not merely a matching endpoint. |
| Residue cylinder | What remains unresolved? Check residue compatibility and retain alternatives after projection until the original source is distinguished. |

All three refer to the same construction. See the [formal architecture](ARCHITECTURE.md#3-three-lattices).

**Orbit toward the eventuality. If a step will not go through, audit why.** Begin at the last checked result and locate the first unaccounted step. If the missing evidence requires its own work, give that smaller problem its own question, scope, and gate. Apply the same process there. Return its evidence to the same gate in the original problem. The goal is unchanged. The smaller proof counts only when it establishes precisely what that gate required.

A blocked step becomes a smaller problem without replacing the original. Other routes may remain open. An audit may also show that a route is impossible under the current rules.

<details>
<summary>Follow a nested replay</summary>

The [finite ternary replay](tools/proof-view/LAYER-EVIDENCE.md) keeps two histories distinct: $202 \to 40 \to 13 \to 1$ and $202 \to 40 \to 1$. Both terminate at $1$. When the witness for $40 \to 13$ is withheld on the first route, that replay retains $202 \to 40$ and stops. Reaching $1$ by the second route does not supply the missing witness.

In the workflow the smaller problem is to establish the exact step $40 \to 13$. If its evidence satisfies the original gate, the first route continues from $40$. A statement that merely reaches $1$ does not perform that work.

The [nested-gate Lean proof](SignalY/ProofViewNestedGate.lean) checks the handoff in this model: the next step consumes the exact point and carrier produced by the preceding step, and the chain retains its origin. The [architecture](ARCHITECTURE.md) states what the record must retain: the affine relation, the witness for the exact step, and the alternatives that remain after projection. These are checks of the stated model, not a claim that the viewer executes the full workflow.

</details>

## Working language

- **Eventuality:** Name the result under construction. It is the goal, not a promise.
- **Bound the problem:** Fix the constraints, preconditions, and success conditions (CPS): what may change, what must hold to begin, and what counts as done.
- **Gate the step:** Examine the evidence for this move. If it is absent or does not fit, the checkpoint does not advance.
- **Orbit:** From the current position, follow the next supported moves toward the eventuality.
- **Audit:** When progress stops, locate the first unaccounted step and determine why.
- **Recover:** Follow retained evidence back to its source. A source that merely fits the result remains a candidate.
- **C:** Instruct the person or agent to continue from the last checked checkpoint without changing the original problem. It does not mean publish.

One word suffices when the record already holds the remainder. The original request, the attempts, and the verified steps remain in separate lanes. That is the **sterile environment**: a proposal remains a proposal until the evidence fits, and a proof does not migrate from one problem to another without an exhibited connection.

<details>
<summary>Controlling an AI conversation through language</summary>

Use affine movement to test whether the AI preserves the original problem as its assumptions, wording and perspective change. [Read the complete working guide](guides/AI-WITH-LANGUAGE.md) for conversational tests, checkpoints, gates, audits and recovery.

</details>

## Proofs and examples by affine shape

The mathematics determines the placement, not the subject. A cage, a number sequence and an affine configuration can share a construction without sharing the same conclusion.

**Midpoint audit:** recover the relationship already proved between the original problem and its intended result. Carry the original hypotheses and witnesses with it; work only on the remaining gate. [Repository-wide midpoint audit](proofs/MIDPOINTS.md) · [All 50 Grand Challenges by midpoint](reports/left-to-solve/grand-challenges/MIDPOINTS.md).

| Shape | Shared midpoint | Remaining gate |
| --- | --- | --- |
| [Translation and coordinate change](proofs/README.md#translation-and-change-of-coordinates) | Move the carrier while preserving or transporting the directed difference. | Establish the extra conditions of the original problem. |
| [Affine combinations and new sites](proofs/README.md#affine-combinations-and-new-sites) | Form new points from existing points, retaining the parent construction. | Prove the new sites exist in the required carrier. |
| [Projection, fibers and residues](proofs/README.md#projection-fibers-and-residues) | Reduce a reading and retain the witness needed to recover its source. | Recover what the projection lost. |
| [Iterated and conditional transport](proofs/README.md#iterated-and-conditional-transport) | Compose movements and recover the path through its intermediate witnesses. | Prove the requested reach, termination or cost bound. |
| [Incidence, intersection and bounded configurations](proofs/README.md#incidence-intersection-and-bounded-configurations) | Join, intersect or extend exact configurations without losing their incidence. | Construct a configuration satisfying all required incidences. |
| [Additive relations and spectral counts](proofs/README.md#additive-relations-and-spectral-counts) | Count original sums, differences and translated pieces without losing multiplicity. | Establish the actual count, uniform bound or limit. |

A discrete ball records which anchors are reachable under a specified movement budget. The witness records how an anchor was reached. [Discrete balls](BALL-GRAPH.md) · [Cage families by affine operation](CAGE-FAMILIES.md) · [Examples](EXAMPLES.md)

Where an argument depends on [metric, probabilistic, algebraic or analytic structure](proofs/README.md#additional-structure-metric-algebraic-and-analytic-conditions), the additional conditions remain explicit. The shared affine shape does not establish a stronger result.

[Full proof area](proofs/README.md) · [Lean source index](proofs/FILES.md) · [Verification record](VERIFICATION.md)

<details>
<summary>Build the Lean proofs</summary>

From the repository root:

```sh
lake build
```

</details>

<details>
<summary>Windows viewer (jank)</summary>

The [viewer](tools/proof-view/DISCRETE-REFERENT-BALLS.md) takes `A B r shift`. Lean accepts `-1 1 2 -4` and rejects `-1 1 3 -4`. The shift is the same. The claim about the difference is not.

Run from the repository root (requires Rust and the repository’s Lean toolchain):

```powershell
cargo run --manifest-path rust/Cargo.toml --locked --bin proof_view -- --referent-balls
```

</details>

## Left to Solve

[Left to Solve](https://lefttosolve.com/) lists math problems: some need a proof, some need a faithful Lean statement, and some are known results that still need a checked proof.

[Browse all 49,602 tracking pages](reports/left-to-solve/problems/README.md) or [open the map by affine structure](reports/left-to-solve/PROBLEMS.md). Each problem keeps its original question, checked work, and next step. The aim is to reuse the mathematics across the entire intake without confusing two different questions or counting a tracking page as a proof. The [working record](reports/left-to-solve/README.md) explains how that evidence is tracked.

[Left to Solve proofs by shape](proofs/LEFT-TO-SOLVE.md) shows what Lean checked and what remains open. The [full proof area](proofs/README.md) also includes work outside the catalog.

**Eventuality: nothing left to solve.** The immediate commitment is to resolve the entire [Pending proofs register](reports/left-to-solve/PENDING.md), submit every eligible source-faithful Lean proof, and retain its review outcome. A checkpoint published here is not a submission to Left to Solve.

<a name="page-title"></a>
<a name="proof-first-architecture-for-recoverable-observation"></a>
<a name="signal-y-discrete-balls-and-recoverable-traversal"></a>
<a name="start-here-one-relation-five-stops"></a>
<a name="core-observational-unit"></a>
<a name="build-a-ball-around-a-locked-relation"></a>
<a name="one-ball-two-movement-rules"></a>
<a name="the-same-four-moves-in-two-spaces"></a>
<a name="how-the-construction-keeps-going"></a>
<a name="what-stays-stable-and-what-transforms"></a>
<a name="14-how-the-design-lets-work-loop-across-flats"></a>

[Manuscript (PDF)](publications/SignalY.pdf) | [Direct download](https://raw.githubusercontent.com/signal-y-observatory/signal-y-observatory/main/publications/SignalY.pdf)  
[Ramanujan - The Shape of Mathematical Thought](RAMANUJAN.md)  
[Technical notes](README-TECHNICAL.md) · [Architecture](ARCHITECTURE.md) · [SIGNAL-Y](SIGNAL-Y.md) · [License](LICENSE)
