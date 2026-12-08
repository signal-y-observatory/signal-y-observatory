<div align="center">

# Signal Y

**Affine relations · Exact witnesses · Residue compatibility**

**B − A = r**

[The three structures](#what-has-to-survive) · [Worked example](#same-surface-result-different-orbits) · [Read the mathematics](#research-publication)

</div>

---

## What is Signal Y?

**Signal Y is a theory of recoverable observation.**

*The proposed theory is stated here at full scope. Its completeness is a claim of the theory, not a result established by the public Lean build.*

Every observation is an endpoint `B` in an affine carrier. Its origin is recoverable if and only if three structures are retained together:

- The **locked displacement** `r = B − A`.
- The **exact witnesses** that distinguish this composition from every other composition with the same result.
- The **residue of sources** that remain possible after any projection.

No further structure is required. Composition, nesting, and representation change are admissible precisely when they preserve these three. Where any of them is lost, recovery is impossible by construction.

The Lean development defines the boundary of what has been admitted under this account. The manuscript records the development. The claim is that the boundary is complete.

<a name="what-has-to-survive"></a>

## What structures does it work with?

| Structure | What it keeps |
| :--- | :--- |
| [Affine lattice](SignalY/AffineLattice.lean) | Affine closure on a shared carrier, where the locked displacement `r = B − A` is independent of the choice of origin. |
| [Exact subset lattice](SignalY/ExactSubset.lean) | Which inputs, records, or other witnesses belong to the original bundle, even when different bundles give the same result. |
| [Residue-cylinder lattice](SignalY/ResidueCylinder.lean) | Which sources still fit after successive projections discard detail, and where further evidence is needed to tell them apart. |

An **eventuality** is the result held fixed while working backward. An **orbit** is one step where all three checks come together: compare the source and result in a common space, retain the exact evidence for the step, and record any sources that still fit. If a missing witness raises a new question, nest it under the result it explains.

**When is the source recoverable?** Within a stated model, the retained evidence identifies a unique source exactly when one admissible source fits it. If several fit, keep them distinct. If none fit, the evidence and the model disagree. This identifies the original source only insofar as the model includes it and the evidence is accurate.

This is the recovery test inside a given model. The broader claim above is that the three structures always suffice to express and check that boundary. The current formal results do not establish that universal claim.

[Formal architecture](ARCHITECTURE.md) · [Maps between the structures](SignalY/ThreeLatticeSequence.lean)

<a name="where-affine-simplification-breaks"></a>

## Same surface result, different orbits

| One bundle | Another bundle |
| :---: | :---: |
| `60 + 40 = 100` | `70 + 30 = 100` |

Hold `100` fixed as `B`. If the running total was `60` before the last entry, the displacement for that step was `40`. But the total alone also fits a starting subtotal of `70` and a displacement of `30`. Both remain possible after projecting the bundle to its total.

The exact run log ties this total to the ordered entries `60` and `40`, so the immediate split is recoverable. If the receipt behind `40` is missing, its origin stays open. Finding that receipt is a nested question; it doesn’t change the locked total or reopen the `60` branch.

<a name="from-mathematics-to-application"></a>
<a name="what-the-orbit-retains"></a>

[Lean](Verify.lean) defines the structures and checks statements about closure, composition, nesting, projection, and recovery under stated hypotheses. [Rust](rust/) implements modeled operations and runs regressions. The [manuscript](#research-publication) records the results and open obligations. A checked statement does not authenticate an external witness, and passing regressions do not establish Lean–Rust equivalence.

---

## Go deeper

The guide below turns the bounded problem into step-by-step instructions for an agent. The technical reference gives the definitions, proofs, and limits behind those steps.

[Eventuality](#eventuality) · [Run the Signal Y prompt](SIGNAL-Y.md) · [Agent instruction](#agent-instruction) · [Formal architecture](ARCHITECTURE.md) · [Verification](#verification) · [Sources](#source-index) · [Historical artifacts](#historical-artifacts)

<details>
<summary><strong>Relational continuity guide</strong> · The harness, eventuality, and agent instructions</summary>

As an application of the foundational affine investigation, the Signal Y relational continuity architecture for human–AI systems keeps an observation tied to the evidence that lets a person or agent recover what it refers to, even when the result moves across sessions, tools, or agents.

**Same result, different source.** Two runs return a total of 100. One used records worth 60 and 40; the other used 70 and 30. The total survives the handoff, but the originating records do not. Signal Y keeps those possibilities distinct unless the retained record IDs and source revision establish which bundle produced the result. A match at the output is not a recovery of the source.

An agent runtime coordinates actions; retrieval supplies context. Neither, by itself, establishes that a handoff preserved the original referent. That is the job of the Signal Y harness.

## Relational harness

### What has to remain recoverable

1. **Affine lock.** Fix the observed endpoint `B`. Where the originating state `A` and `B` share an affine carrier, `B − A = r` gives the displacement without depending on a choice of origin. The endpoint alone determines neither the source nor the movement.
2. **Exact membership.** Retain which witnesses belong to the original bundle. Equal aggregates do not make their bundles interchangeable.
3. **Residue compatibility.** Track what survives each projection. If distinct sources become indistinguishable, keep the alternatives open and identify what evidence would separate them.

At a tool or session boundary, retain the map, its input, and its output. Nest a dependency under the observation it explains rather than replacing that observation. If a handoff changes the referent, return to the last supported witness, repair the link, and trace it forward again. If the evidence is missing, leave the gap open.

### Eventuality

An **eventuality** is the concrete result you hold fixed while working backward: an output, state change, claim, or artifact. It does not have to be the end of the work. Start with the result itself, pin its context, and recover the producer, inputs, and dependencies from retained witnesses.

The displacement `r` is the net difference, not the ordered route. Recover the route from its own witnesses, then follow it forward. State whether the reconstruction reaches the original, matches only a projection, or stops at an unsupported link. The recovered artifact can then become the eventuality for the next inquiry.

### What the proofs admit

[Recovery and composition](Audit.lean) state what follows from injective transport and what requires a shared intermediate witness. [Locked transitions](SignalY/ThreeLatticeSequence.lean) carry the root relation through a modeled step. The [projection boundary](SignalY/ProjectionBoundary.lean) shows why two sources can agree after projection without sharing an original witness.

A movement enters the verified chain only when the applicable declaration's hypotheses are established. If the evidence is missing, leave the link open. Lean is the boundary for what can be claimed as a verified movement. It checks what follows from the supplied witnesses; it does not authenticate an external observation or control an agent's tools. The manuscript, Lean proofs, and Rust regressions are separate forms of evidence.

<!-- The agent instructions below mirror SIGNAL-Y.md. Keep the two copies in sync. -->

### Agent instruction

#### Start at the eventuality

Start from the result to explain: an output, a state change, an artifact, or a claim. Retain the original observation. In a repository, pin the revision and any relevant working-tree changes. Identify the entry point, input, and configuration behind the observed result when they are known. If no target was supplied, take one primary entry point or published artifact and state which one. Do not begin with a directory tour or take the README as proof.

#### Recover the movement

**B − A = r.** Keep the endpoint `B` fixed while working backward to its originating state `A` and displacement `r`. Recover the ordered movement separately from its witnesses. In an affine carrier this means `A + r = B`. If an edge changes carriers, name the map and retain its input and output; do not subtract unlike objects.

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

</details>

<a name="human-cognition-and-language"></a>
<a name="where-it-came-from"></a>

### Historical artifacts

Signal Y grew out of James’s practice of holding a result fixed and working backward from what the evidence still supports. It formalizes the practice, not a neural mechanism.

[Browse the full catalog](historical-artifacts/README.md) | [Read the AI-side historical account](historical-artifacts/Signal-Y-The-AI-Side-Historical-Account.md)

The catalog groups early practice and language, technical drafts, and patent working drafts. Each entry keeps the filename, creation date, and description together.

## Research publication

- **[Reading edition (PDF)](publications/SignalY-Reading-Edition.pdf):** 59 pages spanning the whole manuscript, with a [source locator](publications/SignalY-Reading-Source-Locator.tsv) back to the original sections.
- **[Current proof manuscript (PDF)](publications/SignalY.pdf):** 406-R130, 509 physical pages. The [evidence index](publications/READING-EDITION-EVIDENCE.md) separates Lean proofs, Rust regressions, and bounded verifier results.
- **[Reading edition evidence index](publications/READING-EDITION-EVIDENCE.md):** stable link from the reading edition to proof updates and their scope.

The reading edition is a stable route through the mathematics. The proof manuscript and evidence index carry the changing verification record. A result in either PDF is not automatically a proof admitted by the public Lean build.

[Publication notes and update rotation](publications/README.md) · [Architecture and mathematical definitions](ARCHITECTURE.md)

<details>
<summary><strong>Technical reference</strong> · Mathematical foundations, verification, and source index</summary>

## Overview

Signal Y develops relational mathematics from a fixed affine reference, followed by explicit changes of representation, recovery conditions, and formal verification. Its working sequence is **affine first**: preserve the locked relation, trace transformations, and distinguish recoverable information from information lost by projection.

The repository contains Lean definitions and proofs. The [current proof manuscript](publications/SignalY.pdf) is a working draft; the [reading edition](publications/SignalY-Reading-Edition.pdf) is maintained separately.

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

At the recorded R65 + R15 integrated checkpoint, the combined occurrence-identity sources passed **721 Lean build jobs** and **239 Rust tests** locally, with **0 failed and 0 ignored** Rust tests. See the [R65 claim-to-proof ledger](publications/406-R65-Verification.md) for the original proof-branch receipt and the integrated build result.

**R65 repository proof checkpoint:** Each nonempty central-lift fiber is a translate of the same terminal kernel. If additive lifts are group lifts, an additive witness forces the fibers to agree. The [Rust regression](rust/tests/exact_terminal_reduction.rs) also checks a reduced central class that has neither lift. [Lean source](SignalY/JointCentralLiftFibers.lean).

**Current manuscript proof receipts (406-R130):** The [evidence index](publications/READING-EDITION-EVIDENCE.md) records standalone Lean checks, witness recovery, checked arithmetic, modeled checker contracts and bounded direct Rust verification. Publication does not itself integrate candidate code into the public libraries or extend the recorded build counts above. Formal Lean/Rust refinement, unrestricted Rust output verification and manuscript-wide certification remain open.

The integrated receipt used `lake build Verify StandaloneVerification` and `cargo test --manifest-path rust/Cargo.toml --locked --release`. These are recorded results, not a fresh HEAD build; Lean build jobs are not theorem counts.

<details>
<summary><strong>Historical verification</strong></summary>

[R15 occurrence verification](publications/406-R15-Verification.md) · [R14 center proof ledger](publications/406-R14-Verification.md) · [R12 errata](publications/406-R12-Errata.md).

The [migration equivalence module](SignalY/MigrationEquivalence.lean) certifies preservation of the exact stage, carrier transport and compressed transport definitions. It is imported by [Verify.lean](Verify.lean).

Integrated migration build at commit `eaea41c`: 394 jobs, exit 0 (existing dependencies reused). Later independent clean baseline receipts are recorded below; a fresh clean build of the current revision is a separate obligation.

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

</details>

<details>
<summary><strong>Build from source</strong></summary>



Install [Lean through Elan](https://lean-lang.org/install/) and Git. The repository pins Lean 4.36.0 in [`lean-toolchain`](lean-toolchain).

```sh
git clone https://github.com/signal-y-observatory/signal-y-observatory.git signal-y
cd signal-y
lake build
lake env lean Audit.lean
cargo test --manifest-path rust/Cargo.toml --locked --release
```

The default Lake targets are `Verify` and `StandaloneVerification`; `Audit.lean` can also be checked explicitly.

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

</details>

## Licensing and review

The software, formal proof sources, and technical documentation are provided under the [MIT License](LICENSE). The research manuscript has a separate [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) license; see the [publication notice](publications/README.md#license).

Copyright © 2026 James.

Mathematical corrections, counterexamples and reproducible verification reports are welcome through [GitHub issues](https://github.com/signal-y-observatory/signal-y-observatory/issues). Include the declaration, source revision and reproduction steps.
