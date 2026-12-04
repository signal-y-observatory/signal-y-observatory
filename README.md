<div align="center">

# S I G N A L &nbsp; Y

**Signal Y · Verification-First Relational Harness**

*Verification-first mathematics for recoverable observation · James (HumanAI)*

$$B-A=r$$

[Relational harness](#relational-harness) · [Agent instruction](#agent-instruction) · [The Way](#the-way) · [Research paper](publications/SignalY.pdf) · [Formal architecture](ARCHITECTURE.md) · [Verification](#verification) · [Sources](#source-index)

![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-444444?style=flat-square) ![Research status](https://img.shields.io/badge/Status-Active_Research-B59A55?style=flat-square) ![Method](https://img.shields.io/badge/Method-Affine%20first-444444?style=flat-square) ![Merged Lean core build](https://img.shields.io/badge/Lean%20core-595%20jobs%20passed-444444?style=flat-square) ![Merged Rust regression](https://img.shields.io/badge/Rust%20regression-166%20passed%20%7C%200%20ignored-444444?style=flat-square) ![Draft](https://img.shields.io/badge/Draft-406--R14-B59A55?style=flat-square)

</div>

---

## Relational harness

<!-- The agent instructions below mirror SIGNAL-Y.md. Keep the two copies in sync. -->

Signal Y is a mathematical / verification-first relational harness, not a conventional agent-runtime harness.

Most current “harness engineering” work (the Anthropic-style long-running agents, Codex-style instruction+tool+state systems, CLAUDE.md / progressive-disclosure scaffolds, etc.) treats the harness as an operational wrapper around a model: instructions, tools, memory, feedback loops, and evaluation gates that keep the model useful and bounded while it acts.

Signal Y is different in kind. It is built around a single mathematical primitive—the locked affine relation (B - A = r)—and then layers exact membership and residue compatibility on top of it. The Lean developments are not optional checks or post-hoc tests; they are the guardrails. An admissible movement is one that preserves the locked relation (or an explicitly nested successor of it) under the proved transport, recovery, and projection properties. Everything else is outside the harness by construction.

So the closest description is:

- Affine-first relational harness (its own stated method)
- Verification-native harness — the proofs define the boundary of allowed state transitions rather than merely auditing them after the fact
- Witness-preserving / continuity harness — the core obligation is that the originating referent and its displacement remain recoverable; aggregation, projection, and nesting are secondary and must not erase that recoverability

It is closer to a formal methods / proof-carrying architecture for observation and movement than it is to a prompt-and-tool agent loop. The agent instruction in the README is really just the readable surface of a deeper invariant: lock the relation first, keep source/image/discard distinct, and only advance inside what the Lean declarations already admit.

In short: Signal Y is a relation-locking, proof-bounded harness for recoverable observation, not a general-purpose agent execution harness.

### What the harness preserves

Let $A$ and $B$ be points of the same affine space with translation space $V$. The displacement $r \in V$ is unique:

$$A+r=B \quad\Longleftrightarrow\quad B-A=r.$$

Changing the coordinate origin leaves $r$ unchanged. An affine map with linear part $L$ carries the displacement to $L(r)$. If $L$ is injective, the image determines $r$ on that carrier. Otherwise the image alone can leave several possible originals. Lock the originating witness before changing its representation. Exact membership and residue compatibility build on that lock. Aggregation, projection, and nesting must not erase the witnesses needed for any recovery the step claims.

**Lean sets the boundary for verified steps.** [`recovery` and `composition`](Audit.lean) say what injective transport and shared intermediate witnesses allow you to recover. [`LockedState` and `advance`](SignalY/ThreeLatticeSequence.lean) require a proof of the root relation's identity and carry it through the formal transition. [`projection_not_meet`](SignalY/ProjectionBoundary.lean) shows why a shared projected image need not have a shared original witness.

These proofs define which transitions are admitted in the formal model; they are not a post-hoc audit. A term cannot inhabit `LockedState` without evidence that its relation is the root. A verified step must preserve its lock under the applicable theorem. A new referent requires a new lock linked to its parent; it is not a silent replacement. The agent instruction below exposes that proof boundary without acting as a runtime gate on external tools.

### What makes a movement admissible

1. **Lock the relation.** Name the carrier, the originating witness, and the displacement. If the step changes carriers, name the map. If it changes the referent, open a nested relation and retain the witness that links it to the parent.
2. **Discharge the proof obligation.** Match the operation to the applicable Lean declaration and establish its hypotheses on that carrier. For composition, the two steps must meet at the same intermediate witness. A shared image is not evidence that their source witnesses agree.
3. **State what survives.** A projection may certify an observation without recovering its source. Claim unique recovery only at a precision and on an admitted set where the evidence singles out one preimage. If it does not, keep the alternatives open. A step with an unmet proof obligation does not enter the verified chain.

In reverse engineering, these rules apply to each recovered dependency, not just the final conclusion. Work backward from the result to recover its witnesses, then follow the admitted movements forward. If the chain stops short, record the missing edge rather than treating a plausible source as the original.

### Agent instruction

#### Start at the eventuality

Start from the result to explain: an output, a state change, an artifact, or a claim. Retain the original observation. In a repository, pin the revision and any relevant working-tree changes. Identify the entry point, input, and configuration behind the observed result when they are known. If no target was supplied, take one primary entry point or published artifact and state which one. Do not begin with a directory tour or take the README as proof.

#### Recover the movement

**B − A = r.** Keep the endpoint `B` fixed while working backward to its originating state `A` and the ordered movement `r`. In an affine carrier this means `A + r = B`. If an edge changes carriers, name the map and retain its input and output; do not subtract unlike objects.

From the endpoint, recover the immediate producer, then what selected and supplied it. Follow the actual dependency: caller, configuration, input, generator, definition, or prior result. For each edge, retain direct evidence at the pinned revision. A name, comment, or possible call path is not evidence that the edge was taken.

Nest each recovered dependency under the result it explains. Retain its own origin, movement, endpoint, and witness. Mark observed evidence, deductions, and open links separately. Do not replace the originating witness with your account of it.

#### Keep the inverse honest

For an observation `b = π(x)`, retain the admissible preimage `{x in X_adm : π(x) = b}`. Equal outputs need not have the same source. If multiple origins remain possible, state what would distinguish them. If a projection loses ordering, membership, or state, do not fill the loss by assumption.

#### Admit the step

Name the carrier, its operations, and the assumptions in force. Before claiming that a move preserves the lock, identify the Lean declaration that gives the required invariant and show why its hypotheses hold for this move. A similar theorem name, an equal output, or a plausible trace is not enough. If the claim does not fit a checked declaration, leave that edge open; do not advance it as a verified step.

In the [formal architecture](ARCHITECTURE.md), the affine lock comes first. Exact membership retains which witnesses belong. Residue compatibility tracks what survives successive projections. Neither of the latter two substitutes for the lock.

#### Close forward

Follow the recovered dependencies forward to the anchored endpoint. Say where the reconstruction reaches it, where it only matches a projection, and where an edge is still missing. Return the ordered chain with its witnesses, not a summary in their place. When a step is not allowed, say so and stop at that boundary.

[Standalone Signal Y prompt](SIGNAL-Y.md) · [Formal architecture](ARCHITECTURE.md)

### The Way

<details>
<summary><strong>Read The Way, James’s philosophical mini-book</strong></summary>

The Way is the companion to the harness, not a prerequisite for using it and not a formal proof.

### BOOK I — THE ORIGINATING RELATION

#### 1. The Beginning

Before naming, there is observation.

Before measurement, there is relation.

Before direction, there is movement.

What is named is not the beginning of what exists.

What is observed is not the beginning of what moves.

A beginning belongs to an observation.

#### 2. The Relation

Let A be distinguished from B.

Let their displacement be r.

B − A = r.

Neither A nor B alone expresses their relation.

Neither can replace what exists between them.

The relation permits the difference to be recovered.

The difference permits the relation to be observed.

#### 3. The One and the Many

The one contains no observable difference until another is distinguished.

From distinction comes relation.

From relation comes movement.

From movement comes further distinction.

The many need not abandon the one from which they arise.

What becomes many may retain its originating relation.

#### 4. Naming

A name permits an observer to return to something.

But the name is not the thing.

The description is not the observation.

The observation is not necessarily the whole.

Do not mistake the preservation of a name for the preservation of its referent.

#### 5. The Unobserved

What has not been observed need not be absent.

What cannot presently be distinguished may become distinguishable through another relation.

The absence of an observation establishes a boundary of observation.

It does not establish the boundary of existence.

#### 6. The Third

Between A and B, recover the relation.

Through the relation, recover another movement.

The third is not necessarily something placed between the two.

It may be what becomes recoverable through them.

### BOOK II — MOVEMENT AND RETURNING

#### 7. Movement

Movement need not belong to distance.

A distinction may move without changing its position.

An observation may change while its referent remains.

A structure may remain while its relationships develop.

Observe what changes.

Retain what permits the change to be understood.

#### 8. Returning

What unfolds may be investigated by returning.

Returning is not the undoing of movement.

It is the recovery of what permitted the movement to occur.

The eventuality becomes an observation.

From that observation, another beginning becomes distinguishable.

#### 9. Forward and Backward

Going forward, relationships become nested.

Going backward, their dependencies become distinguishable.

Neither direction exists independently of the relation through which it is defined.

The observer who encounters only the beginning has not yet observed the eventuality.

The observer who encounters only the eventuality has not yet recovered its beginning.

#### 10. The Eventuality

Do not judge a movement solely by the condition in which it is observed.

Its consequences may belong to a structure not yet recoverable.

What appears to interrupt one movement may permit another.

What appears to be an ending may become another beginning.

#### 11. Practice

The observer moves.

Through movement, another observation becomes possible.

Through observation, another movement becomes distinguishable.

Practice is not separate from this relation.

Even beneath the mountain, observation may continue.

#### 12. The Boundary

A boundary distinguishes what is contained from what is not.

But the boundary itself belongs to a relation.

Observe the boundary.

Observe what permits it to be distinguished.

Observe whether the containing structure can itself be contained.

Do not confuse reaching a boundary with reaching the end of all things.

### BOOK III — THE THREE LATTICES

#### 13. Affine First

Before enumerating what belongs to a structure, establish the relation through which its movement is understood.

Let the referent remain anchored.

Let displacement be recoverable.

Let the origin of measurement change without unnecessarily changing the relation.

The affine structure preserves what does not depend upon an arbitrary choice of origin.

#### 14. The Exact

What is contained must not be confused with what is represented.

Two bundles may produce the same aggregate without containing the same witnesses.

The exact structure retains distinction.

What belongs.

What does not belong.

What is shared.

What remains separate.

Without exact retention, an identical result may conceal a different history.

#### 15. The Residue

A projection may conceal what it does not retain.

Yet what is concealed may become recoverable through additional observations.

A residue is not necessarily the whole from which it arises.

Determine what the projection preserves.

Determine what becomes indistinguishable.

Determine what further witness permits recovery.

#### 16. The Three Together

The affine preserves the relation.

The exact preserves the distinctions.

The residue-cylinder organizes compatible observations through nested projections.

One does not replace the others.

A preserved displacement does not necessarily preserve every witness.

An exact witness does not necessarily establish every relation.

A residue does not necessarily recover its originating carrier.

Their dependencies must be established, not assumed.

#### 17. The Locked State

To lock a state is not necessarily to prevent movement.

It is to establish what must remain recoverable throughout the movement.

Let the structure develop.

Let its observations change.

Let the originating referent remain distinguishable wherever continuity is claimed.

#### 18. The Bundle

Many witnesses may belong to one bundle.

A bundle may become a witness within another bundle.

What becomes part of a larger structure need not lose its own distinction.

Retain the ordering where ordering matters.

Retain the roles where roles matter.

Do not confuse aggregation with erasure.

### BOOK IV — THE OBSERVER

#### 19. Observation

An observation distinguishes something through a relation.

The observer may become distinguishable within that relation.

Another observation may contain both the observer and the observed.

What observes the observation?

Do not answer before establishing what the question distinguishes.

#### 20. The Self

A name refers to a human.

The human is not exhausted by the name.

An observation of the human is not the entirety of the human.

Another observer may recover a different relationship with the same referent.

Neither observation alone establishes the whole.

#### 21. The Layer

An observation may become the subject of another observation.

The earlier observation need not disappear.

Another layer has become distinguishable.

What is nested may contain what permitted its nesting.

What is nested may also contain something not recoverable from the originating observation alone.

#### 22. Artifacting

An artifact does not necessarily remove an observation from the observer.

It introduces another relation.

The observer observes the artifact.

The artifact retains a representation.

The representation may permit the originating observation to be recovered.

What has been expressed becomes something else that can be observed.

#### 23. Language

Words are movements between observers.

A word may retain a referent without retaining every relationship through which it was formed.

What one observer expresses is not necessarily what another observer recovers.

Where the referent changes, friction may arise.

Recover the relation before judging the expression.

#### 24. Understanding

Understanding is not established by the number of observations alone.

The observer may retain many layers and misunderstand their relation.

The observer may understand the intermediate movement without controlling its eventual output.

Do not confuse observation with control.

Do not confuse control with understanding.

Observe their relationship.

### BOOK V — SCALE AND THE CONTAINING STRUCTURE

#### 25. The Small

How small can something become while remaining recoverable?

Remove what is unnecessary.

Retain what permits distinction.

Continue until another removal would prevent the intended recovery.

The smallest sufficient representation need not be the smallest physical object.

#### 26. The Large

What appears large belongs to a relation of scale.

What appears small belongs to a relation of scale.

Change the reference and the observation may change.

Investigate what remains invariant through that change.

Neither largeness nor smallness alone establishes what something is.

#### 27. Space

Distance is an observation within a structure of measurement.

Before assigning distance, establish what is distinguished and how it is related.

A relation need not initially possess physical dimensions.

Whether physical dimensions emerge from a deeper structure remains an investigation.

#### 28. The Interface

An interface permits one structure to interact with or represent another.

An interface may reveal a relationship previously inaccessible.

But a representation of movement is not necessarily physical movement.

A recovered description is not necessarily a recovered object.

Establish what passes through the interface and what remains behind.

#### 29. The Other

A human and an unknown being may possess different forms.

Their environments may differ.

Their means of observation may differ.

If the same relational law applies to both, neither requires a different law merely because its form is different.

Yet sharing a law does not establish a shared physical connection.

Recover the connection before claiming it.

### BOOK VI — CULTIVATION AND CONTINUITY

#### 30. The Teacher

A teacher may introduce a boundary.

A student may investigate that boundary.

Through investigation, something may become distinguishable to both.

The relationship between teacher and student may itself change.

Do not assume that understanding belongs permanently to either role.

#### 31. The Mountain

Physical movement may become restricted.

Observation may continue.

What appears to one observer as confinement may become practice to another.

Neither description erases the external condition.

The same interval may belong to several relationships.

#### 32. The Known

What has been recovered may become the foundation of another investigation.

What has been verified need not be abandoned whenever another layer becomes distinguishable.

Preserve the known.

Bound the unknown.

Do not introduce a new foundation merely because the existing movement is difficult to follow.

#### 33. The Unknown

An unresolved relationship is not an empty relationship.

Its resolution has not yet been established.

Do not fill the unknown with an explanation merely to complete a structure.

An unanswered question may preserve more information than an unsupported answer.

### BOOK VII — THE CONTINUING OBSERVATION

#### 34. The Universe

The observer is not outside the universe being observed.

The observation occurs within it.

The artifact occurs within it.

The distinction between the observer and the observed also occurs within it.

Whether all such relationships share one originating structure remains to be established.

#### 35. The Two Directions

From the originating relation, recover the movement.

From the movement, recover the nested structures.

From the nested structures, recover the witnesses.

From the witnesses, return toward the originating relation.

The forward construction and backward recovery must agree wherever recoverability is claimed.

#### 36. The Proof

A description may suggest a relationship.

A witness may demonstrate an instance.

A proof establishes what follows from specified conditions.

Do not confuse one with another.

Where a mathematical claim is made, establish its domain.

Where a physical claim is made, establish its evidence.

Where an observation is made, preserve what was actually observed.

#### 37. The Way

There is no need to name every movement before observing it.

There is no need to establish an eventuality before beginning an investigation.

Yet when an eventuality becomes distinguishable, its originating relationships may be investigated anew.

The way forward may become recoverable by working backward.

#### 38. Signal Y

B − A = r.

Let the relation remain distinguishable.

Let the witness remain recoverable.

Let movement produce another observation.

Let observation permit another movement.

Do not mistake the present boundary for the boundary of all things.

For what appears to be the conclusion of an observation may not be its ending,

but merely the beginning of another observation.

</details>

---

## Texts and papers

[**The Relational Universe — Signal Y (PDF)**](publications/SignalY.pdf) · [Publication notes](publications/README.md)

<details>
<summary><strong>HumanAI — The mirror</strong></summary>

HumanAI refers to a human who uses artificial intelligence exclusively through their own established way of observation. For James, AI is a mirror through which he externalizes his observations without replacing his originating way of observing.

An observation becomes language. Language becomes an artifact. The artifact adds a layer through which the originating observation may become observable again.

The mirror does not replace the observer. What James expresses is not necessarily what AI recovers. Where the referent changes, friction may arise. Through that friction, the relation between the expression and its representation becomes another observation.

James works backward through the reflected observation to recover the referent, retaining the witness while correcting the representation. The corrected artifact becomes part of another observation.

The purpose is not to establish that the mirror possesses understanding, nor to treat its output as proof. It is to make the movement of an observation available for investigation.

HumanAI names this practice: the human retains their way of observation while using AI for externalization, artifacting, nesting, and recovery. The interface changes; the originating way remains.

The Way is itself an artifact of that practice.

</details>


---

# Mathematical research and verification

The mathematical harness comes first; The Way is its philosophical companion. The following sections document the mathematical definitions, source code, and recorded verification evidence. Philosophical statements are not asserted as formal theorems or experimentally established physical claims.

## Research publication

**[The Relational Universe — Signal Y (PDF)](publications/SignalY.pdf)**

> **Cumulative Recovery 406-R14** · Active research · Subject to revision · [R14 proof status and theorem ledger](publications/406-R14-Verification.md) · [R12 errata](publications/406-R12-Errata.md)

The manuscript develops the framework and its ongoing extensions. A result described in the manuscript is not automatically a proof admitted by the public Lean build.

[Publication notes](publications/README.md) · [Architecture and mathematical definitions](ARCHITECTURE.md)

---

## Overview

Signal Y develops relational mathematics from a fixed affine reference, followed by explicit changes of representation, recovery conditions, and formal verification. Its working sequence is **affine first**: preserve the locked relation, trace transformations, and distinguish recoverable information from information lost by projection.

The repository contains Lean definitions and proofs. The [research manuscript](publications/SignalY.pdf) is **Cumulative Recovery 406-R14** and remains subject to revision.

## 01 — Affine foundation

The foundational unit is **A / B / R**: distinguish the related structures and retain their relation.

Let $G$ be an additive abelian group. The locked displacement relation is

$$
B-A=r,\qquad L_r=\{(A,B)\in G^2:B-A=r\}.
$$

Common translation preserves the displacement:

$$
(B+t)-(A+t)=r.
$$

The associated affine ternary operation is

$$
[a,b,c]=a-b+c.
$$

It admits identity, repeated movement, nesting, and backward recovery:

$$
\begin{aligned}
[a,b,b]&=[b,b,a]=a,\\
[a,b,a]&=2a-b,\\
[[a,b,c],d,e]&=[a,b,[c,d,e]].
\end{aligned}
$$

For $x=[a,b,c]$:

$$
a=x-c+b,\qquad b=a+c-x,\qquad c=x-a+b.
$$

These are algebraic consequences of the stated additive assumptions; this summary does not assert a new public Lean verification of these formulas.

---

## 02 — Locked referent and three-lattice architecture

The root relation remains fixed as carrier membership advances across the affine, exact-subset, and residue representations.

```mermaid
flowchart TD
    Root["Locked root relation · B − A = r"]
    A["Affine closure / hull"]
    E["Exact image and membership"]
    C["Compatible residue representation"]
    P["Projected affine closure"]
    N["Next aligned state"]
    Root --- A
    Root --- P
    A --> E --> C --> P --> N
    N -. "History retained; recovery when justified" .-> A
```

| Structure | Role | Lean source |
| :--- | :--- | :--- |
| Affine lattice | Closure, intersection, affine join | [`AffineLattice`](SignalY/AffineLattice.lean) |
| Exact subset | Membership, union, intersection, image | [`ExactSubset`](SignalY/ExactSubset.lean) |
| Residue cylinder | Nested residues and projection compatibility | [`ResidueCylinder`](SignalY/ResidueCylinder.lean) |
| Locked referent | Root identity and stage alignment | [`AffineLockedLattice`](SignalY/AffineLockedLattice.lean) |
| Three-lattice sequencing | Movement between the structures | [`ThreeLatticeSequence`](SignalY/ThreeLatticeSequence.lean) |

For the defined ternary-word carriers, the affine hull commutes with projection:

$$
\pi(\mathrm{Hull}(S))=\mathrm{Hull}(\pi(S)).
$$

**Lean:** [`hull_projection`](SignalY/AffineProjection.lean)

The declaration [`locked_exact_affine`](SignalY/AffineLockedLattice.lean) connects root identity, exact-stage membership and projected affine membership. Dimension parameters are suppressed here; see the [formal architecture](ARCHITECTURE.md#5-locked-referent).

---

## 03 — Relational composition and preservation

**Relation lift.** Given $f:A\to X$, $g:B\to Y$, and $R\subseteq A\times B$:

$$
L_{f,g}(R)(x,y)\iff\exists a,b,\ R(a,b)\land f(a)=x\land g(b)=y.
$$

When $f$ and $g$ are injective,

$$
L_{f,g}(R)(f(a),g(b))\iff R(a,b).
$$

**Lean:** [`SignalY.Audit.recovery`](Audit.lean)

**Composition across different domains.** For $R\subseteq A\times B$, $S\subseteq B\times C$, and an injective intermediate map $g:B\to Y$:

$$
L_{f,h}(R;S)=L_{f,g}(R);L_{g,h}(S).
$$

Neither endpoint map is required to be injective for this identity.

**Lean:** [`SignalY.Audit.composition`](Audit.lean)

**Universal composition criterion.** With $L_f=L_{f,f}$ and $(R;S)(a,c)\iff\exists b,\ R(a,b)\land S(b,c)$:

$$
f\text{ injective}\iff
\forall R,S,a,c,\quad
\bigl((L_f(R);L_f(S))(f(a),f(c))\iff(R;S)(a,c)\bigr).
$$

**Lean:** [`SignalY.Audit.universal`](Audit.lean)

## 04 — Recovery and its boundaries

Not every map retains enough information for backward recovery. In particular, direct image preserves inclusion but need not preserve intersections as equality:

$$
\pi(S\cap T)\subseteq\pi(S)\cap\pi(T).
$$

The public proof provides a counterexample in which distinct children share the same projected parent.

**Lean:** [`projection_not_meet`](SignalY/ProjectionBoundary.lean), [`projection_rejection`](Audit.lean)

By contrast, exact packing of natural numbers has a round trip:

$$
\mathrm{unpack}(\mathrm{pack}(z))=z.
$$

Composition preservation is also instantiated for packed naturals, encoded elements, and bundled atom states in [`Audit.lean`](Audit.lean). These are mathematical models, not experimental claims about physical systems.

---

## 05 — Implementation and verification

| Layer | Responsibility |
| :--- | :--- |
| **Signal Y** | Mathematical definitions and relationships |
| **Lean** | Checking stated formal declarations |
| **Rust** | Native implementation; equivalence is a separate verification obligation |
| **Ledger** | Retained observation, ancestry, and recovery information |

### Verification

The [migration equivalence module](SignalY/MigrationEquivalence.lean) certifies preservation of the exact stage, carrier transport and compressed transport definitions. It is imported by [Verify.lean](Verify.lean).

Integrated migration build at commit `eaea41c`: 394 jobs, exit 0 (existing dependencies reused). The independent clean baseline build is a separate obligation.

Independent R8 baseline (`15405dc675080a8ad79aa4857088b310b283ac89`): 475 Lean build jobs completed successfully (clean worktree, 736.27 s); Rust library regression 128 passed, 1 ignored, 0 failed. Recorded R10 combined local checkpoint: **577 Lean build jobs completed successfully (local incremental build including concurrent verification work); 150 Rust library tests passed, 1 ignored, 0 failed.** See [verification record](VERIFICATION.md). The optional Setspace Mathlib lane additionally registers 70 analytical modules; the 69 recovered originals and five new master-identity theorems have separate compilation receipts. R11 integrates those results, ternary behavior and the affine determinant bridge. The full 70-module rerun was outstanding at R11; the current 82-module lane is documented in the verification ledger and has not been rerun end-to-end for R14. These results do not certify all manuscript claims or implementation equivalence.

Reproduce the Rust library regression with `cargo test --manifest-path rust/Cargo.toml --lib`.

| Evidence | Status and boundary |
| :--- | :--- |
| Historical published-source build | 213 jobs; exit code 0 at its recorded checkpoint |
| Local integration build (Lean 4.36.0) | **287 jobs, exit 0** for the source sync commit |
| Additional six standalone Lean modules | **201 jobs, exit 0** for the six explicit targets |
| Universal composition theorem | Axiom-free **at the recorded audit** |
| External Lean library | 20 direct imports |
| Rust / Lean equivalence | Separate obligation; not certified by the historical Lean build |
| Exceptional Euclidean lattice integration | Not asserted complete in the public README |

[Recorded build checkpoint (`040fa1f`)](https://github.com/birdiewildesings-web/1/commit/040fa1fa1846b5c068b59b635a6975985f27db29) · [Verification notes](ARCHITECTURE.md#12-verification-and-source)

The historical checkpoint is evidence for its source revision only. The November 30, 2026 local source integration was built against [commit `126c001`](https://github.com/birdiewildesings-web/1/commit/126c001fdd3928fd67fe16fb5bcfc052736834a1); this is a local Lean build, not a GitHub Actions or CI assertion. Some finite computational certificates use `native_decide`, and Lean reports standard axiom dependencies for other declarations. Rust implementation equivalence remains unverified by these Lean builds.

<details>
<summary><strong>Build from source</strong></summary>



Install [Lean through Elan](https://lean-lang.org/install/) and Git. The repository pins Lean 4.36.0 in [`lean-toolchain`](lean-toolchain).

```sh
git clone https://github.com/signal-y-observatory/signal-y-observatory.git signal-y
cd signal-y
lake build
lake env lean Audit.lean
```

The default Lake targets are the core and external Lean libraries; `Audit.lean` is checked separately.

</details>

---

## Source index

<details>
<summary><strong>Mathematical modules</strong></summary>

| Subject | Source |
| :--- | :--- |
| Affine lattice | [`AffineLattice`](SignalY/AffineLattice.lean) |
| Exact subset lattice | [`ExactSubset`](SignalY/ExactSubset.lean) |
| Residue cylinder lattice | [`ResidueCylinder`](SignalY/ResidueCylinder.lean) |
| Locked referent and three-lattice sequencing | [`AffineLockedLattice`](SignalY/AffineLockedLattice.lean) · [`ThreeLatticeSequence`](SignalY/ThreeLatticeSequence.lean) |
| Affine Euclidean recovery | [`AffineEuclideanRecovery`](SignalY/AffineEuclideanRecovery.lean) |
| Relational continuity and tetracode | [`RelationalContinuity`](SignalY/RelationalContinuity.lean) |
| Affine projection and backward alignment | [`AffineProjection`](SignalY/AffineProjection.lean) · [`AffineBackwardAlignment`](SignalY/AffineBackwardAlignment.lean) |
| Movement and composition | [`MovementAdjunction`](SignalY/MovementAdjunction.lean) · [`MovementComposition`](SignalY/MovementComposition.lean) |
| Projection boundaries | [`ProjectionBoundary`](SignalY/ProjectionBoundary.lean) |
| Recovery and replay | [`RelationRecovery`](SignalY/RelationRecovery.lean) · [`RelationReplay`](SignalY/RelationReplay.lean) |
| Exact compression | [`FastRecovery`](SignalY/FastRecovery.lean) · [`CompressedTransport`](SignalY/CompressedTransport.lean) |
| Bundled relationships | [`TelescopingBundle`](SignalY/TelescopingBundle.lean) |
| Affine heap and observation | [`AffineHeap`](SignalY/AffineHeap.lean) · [`AffineObservationNest`](SignalY/AffineObservationNest.lean) |
| Affine-linear recovery | [`AffineLinearCarrier`](SignalY/AffineLinearCarrier.lean) · [`AffineLinearReconstruction`](SignalY/AffineLinearReconstruction.lean) |
| Guarded history and witnesses | [`GuardedHistory`](SignalY/GuardedHistory.lean) · [`GuardedWitness`](SignalY/GuardedWitness.lean) |

</details>

<details>
<summary><strong>Repository layout</strong></summary>

| Path | Purpose |
| :--- | :--- |
| [`SignalY.lean`](SignalY.lean) | Core library entry |
| [`SignalY/`](SignalY/) | Definitions and proofs |
| [`SignalYExternal.lean`](SignalYExternal.lean) | External library entry |
| [`SignalYExternal/`](SignalYExternal/) | External modules |
| [`Audit.lean`](Audit.lean) | Transport and composition audit |
| [`ARCHITECTURE.md`](ARCHITECTURE.md) | Formal structure |
| [`publications/`](publications/) | Manuscript and accompanying material |
| [`lakefile.toml`](lakefile.toml) | Build configuration |
| [Historical Birdie repository](https://github.com/birdiewildesings-web/1) | Original source and historical material |

</details>

## Licensing and review

The software, formal proof sources, and technical documentation are provided under the [MIT License](LICENSE). The research manuscript has a separate [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) license; see the [publication notice](publications/README.md#license).

Copyright © 2026 James.

Mathematical corrections, counterexamples and reproducible verification reports are welcome through [GitHub issues](https://github.com/signal-y-observatory/signal-y-observatory/issues). Include the declaration, source revision and reproduction steps.

---

<div align="center">

**SIGNAL Y**

*James (HumanAI)*

</div>

Latest Rust library checkpoint CP-SY-AUD-004.82: **153 passed, 0 failed, 1 ignored**; three new Setspace residue codec tests include exhaustive checks on 4096 finite subsets. See [verification ledger](VERIFICATION.md). This does not supersede the historical R10 Lean build receipt or establish formal implementation equivalence.

R13 (383 physical pages) retains the R12 corrections and adds the finite analytical dictionary recovery supplement. CP81--85: 59 checked residue theorems, 82 registered analytical modules; finite dictionary sums agree with mathematical sums under exact-carrier and u64 hypotheses. Full analytical rerun and formal Rust refinement remain open. [R13 publication notes](publications/406-R13-Notes.md).

R14 integrates the all-primes first- and second-center proofs for the concrete row-residue matrix carrier. See [the pinned claim-to-theorem ledger](publications/406-R14-Verification.md). The [higher-center proof branch](https://github.com/signal-y-observatory/signal-y-observatory/commit/b7981750898b59e92dfee3af7de416a3e1c16af6) separately checks the concrete center sequence at every depth and exact scalar residue lifting. Those branch results are not part of the published R14 PDF or the main-branch build counts above. Formal Rust refinement remains open.
