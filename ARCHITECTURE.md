# Signal Y — Architecture

**Relational mathematics · Representation · Movement · Continuity**

[Overview](README.md) · [Source](SignalY/) · [External library](SignalYExternal/) · [Audit](Audit.lean)

[Midpoint audit](proofs/MIDPOINTS.md): the shared proved relationship joins original hypotheses to the intended result without conflating either endpoint.

## 1. Structure

Signal Y connects mathematical structures through recoverable relationships. It operates on carriers, relations, closure, projection, composition and representation changes.

A/B/R is the foundational unit:

| Component | Definition |
|---|---|
| A | Source structure |
| B | Related structure |
| R | Relation between A and B |

A and B retain their distinction. R specifies their connection. Movement changes the representation or carrier through defined operations. Continuity concerns the relationships retained through that movement.

| Component | Function |
|---|---|
| Signal Y | Mathematical structure |
| Lean | Formal verification |
| Tracework | Execution and integration |
| Ledger | Observation, ancestry and recovery |

<a name="nested-layers-and-carriers"></a>

### Nested flats and carriers

A **flat** is an affine subspace used to scope a comparison. Inward traversal follows a retained address to the flat and its witnesses. Outward traversal lets a containing flat use a record of the inner flat as one object. A gate states the invariant and evidence needed for the crossing or recovery claim.

An **affine subspace** is closed under affine combinations in its ambient carrier. Mathematical nesting is inclusion of subspaces; carrying an address for an inner flat is not proof of that inclusion. For different carriers, specify the representation map and its applicable hypotheses. This vocabulary does not change the formal definitions below.

## 2. Relational transport

For maps $f:A\to X$ and $g:B\to Y$, the transported relation is

$$
L_{f,g}(R)(x,y)=\exists a,b,\ R(a,b)\land f(a)=x\land g(b)=y.
$$

Injective endpoint maps recover the original relation at represented endpoints. Injectivity of the intermediate map preserves and reflects relational composition.

For a single map $f:A\to X$, the universal composition condition is equivalent to injectivity:

$$
\begin{aligned}
&\exists x,\ L_f(R)(f(a),x)\land L_f(S)(x,f(c))\\
&\qquad\Longleftrightarrow \exists b,\ R(a,b)\land S(b,c).
\end{aligned}
$$

The equivalence holds for every pair of binary relations and represented endpoints precisely when $f$ is injective.

Declarations: [recovery, composition, audit, universal](Audit.lean).

## 3. Three lattices

| Structure | Operation | Source |
|---|---|---|
| Affine | Closure under the ternary third-point operation; intersection and hull of union | [RecursiveAffine](SignalY/RecursiveAffine.lean), [AffineLattice](SignalY/AffineLattice.lean) |
| Exact subset | Membership, union, intersection and relational image | [ExactSubset](SignalY/ExactSubset.lean) |
| Residue cylinder | Nested ternary residues and compatible projection | [ResidueCylinder](SignalY/ResidueCylinder.lean), [CylinderConnection](SignalY/CylinderConnection.lean) |

The structures retain distinct operations. Their connections are defined by projection, encoding and membership equivalences.

For the defined ternary-word carriers:

$$
\pi(\operatorname{Hull}(S))=\operatorname{Hull}(\pi(S)).
$$

Affine closure is the least closed predicate containing the generators. Projection commutes with this closure. Exact projected membership corresponds to membership in the encoded residue stage.

## 4. Affine-first sequencing

~~~mermaid
flowchart LR
    S["Generators"] --> H["Affine hull"]
    H --> E["Exact projected image"]
    E --> C["Residue representation"]
    C --> P["Projected affine hull"]
    P --> N["Next advance"]
~~~

The sequence connects affine closure, exact image and residue encoding. The projected affine hull supplies the carrier for a subsequent advance.

| Declaration | Operation |
|---|---|
| cycle | Equivalence of exact, residue and projected affine membership |
| cycle_closed | Closure of the resulting carrier |
| cycle_repeat | Composition of two successive stages |
| stage_join | Correspondence between residue-stage union and affine join |
| locked_exact_affine | Root identity and stage membership equivalence |

Sources: [ThreeLatticeSequence](SignalY/ThreeLatticeSequence.lean), [AffineLockedLattice](SignalY/AffineLockedLattice.lean), [AffineProjection](SignalY/AffineProjection.lean).

## 5. Locked referent

A locked state contains a relation, its equality to a fixed root relation, and a carrier predicate.

~~~lean
structure LockedState (A B : Type)
    (root : Tracework.Rel A B) (n : Nat) where
  relation : Tracework.Rel A B
  identity : relation = root
  carrier : Word n → Prop
~~~

Advance transforms the carrier and retains the relation and identity field.

| Declaration | Relationship |
|---|---|
| locked_transition | Transport equivalence corresponds to relation equality under injective endpoint encodings |
| locked_history | Successive transport equivalences retain the initial relation |
| advance_locked | Advance retains root identity |
| advance_alignment | Advanced membership corresponds to the projected affine hull |
| affine_locked_advance | Root identity and closed-target containment under backward alignment |
| affine_locked_repeat | Root identity and target containment across two successive advances |

Source: [ThreeLatticeSequence](SignalY/ThreeLatticeSequence.lean).

## 6. Movement and backward alignment

Movement uses relational composition, forward images and residuals.

For a relation $R$ and predicates $S,Q$:

$$
R_*(S)\subseteq Q\iff S\subseteq R^*(Q).
$$

The forward image collects reachable targets. The residual identifies sources whose related targets satisfy the target condition.

For affine-closed targets, backward alignment transfers containment of the projected hull to a condition on the original generators.

| Source | Function |
|---|---|
| [MovementBridge](SignalY/MovementBridge.lean) | Parent relations and carrier movement |
| [MovementAdjunction](SignalY/MovementAdjunction.lean) | Forward/residual correspondence |
| [MovementComposition](SignalY/MovementComposition.lean) | Nested movement |
| [AffineBackwardAlignment](SignalY/AffineBackwardAlignment.lean) | Generator-level alignment |
| [AffineRepeatedHorizon](SignalY/AffineRepeatedHorizon.lean) | Repeated projection |
| [ProjectionBoundary](SignalY/ProjectionBoundary.lean) | Projection collisions and failure of meet preservation |

## 7. Carrier encoding and recovery

Natural numbers are represented by dependent-width ternary words.

~~~lean
def Packed := Sigma Word

def pack (z : Nat) : Packed :=
  ⟨width z, carrier (width z) z⟩
~~~

$$
\operatorname{unpack}(\operatorname{pack}(z))=z.
$$

Exact recovery supplies injectivity. Injectivity supplies relation recovery and composition transport.

| Source | Function |
|---|---|
| [CarrierCapacity](SignalY/CarrierCapacity.lean) | Carrier capacity |
| [MinimalCarrier](SignalY/MinimalCarrier.lean) | Minimal carrier representation |
| [FastWidth](SignalY/FastWidth.lean) | Width calculation |
| [FastRecovery](SignalY/FastRecovery.lean) | Exact recovery |
| [CompressedTransport](SignalY/CompressedTransport.lean) | Packed relation transport |
| [CompressedComposition](SignalY/CompressedComposition.lean) | Composition across packed carriers |
| [TelescopingBundle](SignalY/TelescopingBundle.lean) | Bundled relationships |

Projection retains specified projected information. Packing retains the encoded natural number. These are distinct operations.

## 8. Mathematical domains

The library contains formal representations of:

| Domain | Modules |
|---|---|
| Ternary words and tetracode | [RelationalContinuity](SignalY/RelationalContinuity.lean), [Proof001](SignalYExternal/Proof001.lean) |
| Carrier refinement and replay | [CarrierRefinement](SignalY/CarrierRefinement.lean), [RelationReplay](SignalY/RelationReplay.lean), [CompositionReplay](SignalY/CompositionReplay.lean) |
| Elements and periodic relations | [AtomicRelations](SignalY/AtomicRelations.lean), [PeriodicBridge](SignalY/PeriodicBridge.lean) |
| Atomic constitution and movement | [AtomicConstitution](SignalY/AtomicConstitution.lean), [AtomicMovement](SignalY/AtomicMovement.lean) |
| Electron populations and configurations | [ElectronAllocation](SignalY/ElectronAllocation.lean), [AtomicConfiguration](SignalY/AtomicConfiguration.lean), [GeneratedSequence](SignalY/GeneratedSequence.lean) |
| Ordering and capacity | [CompleteOrder](SignalY/CompleteOrder.lean), [UnboundedCapacity](SignalY/UnboundedCapacity.lean) |
| Conservation and interaction | [AtomicConservation](SignalY/AtomicConservation.lean), [AtomicInteraction](SignalY/AtomicInteraction.lean) |
| Nuclear transitions | [NuclearTransition](SignalY/NuclearTransition.lean), [AtomicNuclearBridge](SignalY/AtomicNuclearBridge.lean) |
| Quark charge and recovery | [QuarkCharge](SignalY/QuarkCharge.lean), [QuarkRecovery](SignalY/QuarkRecovery.lean) |
| Atomic history | [AtomicHistory](SignalY/AtomicHistory.lean) |

These modules operate on mathematical definitions of their respective domains.

## 9. External mathematics

[SignalYExternal.lean](SignalYExternal.lean) imports 20 modules. The library contains finite checks, mathematical constructions and relational connections.

External source integration records the source declaration, revision, dependencies, carrier mapping, hypotheses and verification result.

Reference corpus: [Lean 100 Theorems](https://leanprover-community.github.io/100.html).

Recorded comparative coverage: 0/100. The independently formalized Cantor baseline and its injective transport passed locally; upstream execution remains unrecorded. Imported module count and comparative coverage are separate measures.

## 10. Continuity of development

The working sequence is:

1. Bound the problem.
2. Identify A, B and R.
3. Trace the relationship backward to its generators.
4. Apply the relevant carrier operations.
5. Verify the resulting relationship.
6. Record the observation, witness and ancestry.
7. Reuse the verified relationship in subsequent work.

Unresolved relationships remain available for further work. Incorrect conclusions are retired without erasing their observational ancestry.

The Ledger maintains continuity of the research process. Compression of history retains recoverable relationships and provenance.

## 11. Extension

Related development directions:

| Component | Function |
|---|---|
| Native Rust kernel | Execute carrier operations, relational movement and locked transitions |
| Proof container | Ingest Lean sources, resolve dependencies and retain verification receipts |
| Tracework workbench | Inspect nested carriers, witnesses, movement and recovery |
| Ledger | Retain and exchange recoverable observations and ancestry |
| Domain integration | Introduce additional structures through explicit carrier mappings and relationships |

The Lean repository contains the formal mathematics. Rust execution, the proof container and Ledger integration are separate development work.

## 12. Verification and source

| Checkpoint | Result |
|---|---|
| Lean | 4.36.0 |
| Published-source build | 213 jobs; exit code 0 |
| Build environment | Native Windows |
| Source comparison | Local and published mathematical sources match apart from line endings |
| Central universal theorem | Axiom-free at recorded audit |
| Application declarations | Dependencies reported through Lean axioms output |

Build checkpoint: [040fa1f](https://github.com/birdiewildesings-web/1/commit/040fa1fa1846b5c068b59b635a6975985f27db29).

~~~sh
lake build
lake env lean Audit.lean
~~~

The default build includes SignalY and SignalYExternal. Audit.lean is checked separately.

| Path | Contents |
|---|---|
| [SignalY.lean](SignalY.lean) | Core library imports |
| [SignalY/](SignalY/) | Mathematical definitions and theorems |
| [SignalYExternal.lean](SignalYExternal.lean) | External library imports |
| [SignalYExternal/](SignalYExternal/) | External mathematical modules |
| [Audit.lean](Audit.lean) | Relational transport and composition audit |
| [lakefile.toml](lakefile.toml) | Build configuration |
| [lean-toolchain](lean-toolchain) | Toolchain |

---

**Signal Y — Observation · Relation · Movement · Continuity**
