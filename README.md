<div align="center">

# S I G N A L &nbsp; Y

**Relational mathematics · Representation · Movement · Continuity**

*Affine invariance · Relational composition · Exact recovery*

[**Read the research paper**](publications/SignalY.pdf) · [Formal architecture](ARCHITECTURE.md) · [Verification](#verification) · [Sources](#source-index)

**James** · Signal Y Research

![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-444444?style=flat-square) ![Research status](https://img.shields.io/badge/Status-Active_Research-B59A55?style=flat-square) ![Method](https://img.shields.io/badge/Method-Affine%20first-444444?style=flat-square)

</div>

---

## Research publication

**[The Relational Universe — Signal Y (PDF)](publications/SignalY.pdf)**

> **Working Draft 323** · Active research · Subject to revision

The manuscript develops the framework and its ongoing extensions. A result described in the manuscript is not automatically a proof admitted by the public Lean build.

[Publication notes](publications/README.md) · [Architecture and mathematical definitions](ARCHITECTURE.md)

---

## Overview

Signal Y develops relational mathematics from a fixed affine reference, followed by explicit changes of representation, recovery conditions, and formal verification. Its working sequence is **affine first**: preserve the locked relation, trace transformations, and distinguish recoverable information from information lost by projection.

The repository contains Lean definitions and proofs. The [research manuscript](publications/SignalY.pdf) is **Working Draft 323** and remains subject to revision.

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

Current combined local checkpoint: **392 Lean build jobs completed successfully; 126 Rust library tests passed, 1 ignored, 0 failed.** See [verification record](VERIFICATION.md). These results do not certify all manuscript claims or implementation equivalence.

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
| [`archive/`](archive/) | Historical material |

</details>

## Licensing and review

The software, formal proof sources, and technical documentation are provided under the [MIT License](LICENSE). The research manuscript has a separate [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) license; see the [publication notice](publications/README.md#license).

Copyright © 2026 James.

Mathematical corrections, counterexamples and reproducible verification reports are welcome through [GitHub issues](https://github.com/signal-y-observatory/signal-y-observatory/issues). Include the declaration, source revision and reproduction steps.

---

<div align="center">

**SIGNAL Y**

*Affine first · Preserve the referent · Verify the movement · Retain continuity*

</div>
