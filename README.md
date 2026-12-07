<div align="center">

# Signal Y

**Why make your problems bigger than they need to?**

```math
B−A=r
```

[Human cognition](#human-cognition-and-language) · [The mechanism](#what-has-to-survive) · [Read the mathematics](#research-publication)

</div>

---

Start with the result you need to explain, not the whole system around it. Keep the evidence that lets you trace it back.

<a name="human-cognition-and-language"></a>

**Signal Y** was developed with a starting observation in mind: working backward from something you hold is part of ordinary human thinking. You can hold a result in mind, look for what produced it, and distinguish what you remember or can verify from what you still have to reconstruct.

The project asks how to put that practice into a form someone else can check. Language can preserve a conclusion without preserving what it refers to, what supports it, or which parts were inferred. Signal Y gives the reverse trace a linguistic and mathematical form so another person, a later session, or an AI system can pick it up without filling in missing links. It formalizes the practice, not the neural mechanism behind it.

Research on [source memory](https://pubmed.ncbi.nlm.nih.gov/12372291/) distinguishes recognizing something from retrieving the context in which it was encountered. That distinction motivates the design. When words become a point of disagreement, the same approach helps locate the difference: are we talking about the same result, tracing it to the same source, or relying on different evidence?

The method makes those distinctions explicit. Fix the result, record the change the evidence supports, retain the exact witnesses, and keep the remaining possibilities open. Then trace forward to see what the recovered steps actually reproduce.

## Where affine simplification breaks

The question is not whether a system can be placed in affine coordinates. It is whether the representation simplifies structure or operations **without erasing the distinctions needed to recover the original**. When distinct sources become indistinguishable, the result alone cannot identify which source produced it. Recovery is limited by the witnesses that were retained.

Start with `B−A=r`. When `A` and `B` share an affine space, `r` records the net change independent of origin. It does not record the path. Signal Y asks how far this relation can support composition, nesting, and growth; where additional structure is required; and where the chosen representation makes recovery impossible.

## What has to survive

Three checks are required:

- **Affine lattice.** Fix the reference and track which changes preserve the locked relation.
- **Exact subset lattice.** Retain the witnesses that distinguish this composition from any other that yields the same result.
- **Residue-cylinder lattice.** After a projection discards detail, track which sources remain compatible with the observation.

An **orbit** combines the three checks in one step. Chaining orbits follows continuity and shows what repeated or nested relations can construct, without treating equal outputs as identical histories.

[Formal architecture](ARCHITECTURE.md)

## From mathematics to application

The harness applies the same test to human–AI work: keep a result bound to its source as it moves across tools, sessions, and representations.

An **eventuality** is the result held fixed while working backward. Retained witnesses are used to recover how it was produced; the recovered steps are then traced forward to determine what they reproduce.

[Lean](Verify.lean) verifies formal statements under their stated hypotheses. [Rust](rust/) implements the modeled operations and tests their behavior. The [manuscript](#research-publication) records development, established results, limitations, and open obligations. None of the three independently establishes the universal research hypothesis.

The objective is not simplification by discarding information. It is **simplification that preserves the relationships required for recovery**.

## Same surface result, different orbits

| **One path** | **Another path** |
| :----------: | :--------------: |
| `60+40=100` | `70+30=100` |

Both yield **100**. If either bundle produced the total, only one is the original orbit. The total does not identify which.

A run log ties the total `100` to the entries `60` and `40`. That recovers the immediate summands. The receipt behind the `40` entry is missing, so its origin remains open. The `60` branch can still be traced. If the receipt is later found and bound to that exact entry, the trace continues from there. The original `100` stays fixed throughout.

The total is the fixed result. The log is the witness for the split. The missing receipt leaves the source of one entry unresolved. Those are three different things the trace has to keep separate.

### What the orbit retains

1. Lock the endpoint `B`. The result remains fixed while working backward.
2. Recover the displacement `B−A=r` when the source is supported. The displacement is the net change; the ordered path requires its own witnesses.
3. Keep the exact witnesses that belong to this bundle.
4. Track what survives projection. Keep compatible sources distinct and state what evidence would separate them.
5. Admit the gap when evidence is missing.

**Lean is the boundary.** A step is verified only when a checked declaration admits it and its hypotheses hold. Rust runs the regressions. The manuscript records the development.

> *Paste a result. Force the reverse. See what the orbit still holds.*

---

## Go deeper

The guide below turns the short walkthrough into step-by-step instructions for an agent.

[Eventuality](#eventuality) · [Run the Signal Y prompt](SIGNAL-Y.md) · [Agent instruction](#agent-instruction) · [Formal architecture](ARCHITECTURE.md) · [Verification](#verification) · [Sources](#source-index)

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

The combined R65 + R15 occurrence-identity sources on `main` passed **721 Lean build jobs** and **239 Rust tests** locally, with **0 failed and 0 ignored** Rust tests. See the [R65 claim-to-proof ledger](publications/406-R65-Verification.md) for the original proof-branch receipt and the integrated build result.

**R65 repository proof checkpoint:** Each nonempty central-lift fiber is a translate of the same terminal kernel. If additive lifts are group lifts, an additive witness forces the fibers to agree. The [Rust regression](rust/tests/exact_terminal_reduction.rs) also checks a reduced central class that has neither lift. [Lean source](SignalY/JointCentralLiftFibers.lean).

**Current manuscript proof receipts:** The standalone §7.317–7.319 checks are documented in the [evidence index](publications/READING-EDITION-EVIDENCE.md). These publication updates do not change the integrated Lean/Rust sources on `main` or the historical build counts above. Formal Lean/Rust refinement and manuscript-wide certification remain open.

#### Historical verification

[R15 occurrence verification](publications/406-R15-Verification.md) · [R14 center proof ledger](publications/406-R14-Verification.md) · [R12 errata](publications/406-R12-Errata.md).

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

</details>

## Licensing and review

The software, formal proof sources, and technical documentation are provided under the [MIT License](LICENSE). The research manuscript has a separate [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) license; see the [publication notice](publications/README.md#license).

Copyright © 2026 James.

Mathematical corrections, counterexamples and reproducible verification reports are welcome through [GitHub issues](https://github.com/signal-y-observatory/signal-y-observatory/issues). Include the declaration, source revision and reproduction steps.
