# Signal Y: Bounded Layers and Recoverable Traversal

## 1. What is a layer?

A **layer** is the name Signal Y gives to a **subspace** when that subspace is used to bound an observation. The subspace is the mathematical object. Calling it a layer describes how the work is organized within it: what referent is held fixed, what can vary, and which evidence supports a move. When the comparison is affine, the locked displacement is `B − A = r`.

A layer is not necessarily a level of complexity, a physical dimension, a step in time, or a particular programming language. Those are possible properties of a layer, not its definition.

The boundary fixes the scope of the observation, not a metric bound. **Affine subspace** keeps its standard mathematical meaning: a subset of an affine carrier closed under affine combinations. The ledger records where to recover the subspace, its lock, and its witnesses. An address does not establish that the subspace exists or that one subspace is included in another.

A **gate** is the condition for taking a named step within a layer or across a layer boundary. For a step between an inner subspace and its containing layer, it names what must remain invariant, including the locked relation where applicable, and the witness or check that establishes the link. If that evidence is absent, insufficient, or incompatible with the layer’s conditions, the step stays **gated**. Record the unmet condition and stop at that link; keep the supported part of the trace.

For Signal Y, the purpose of establishing a layer is to control how big the problem is allowed to become. Instead of carrying everything that could possibly relate to an observation, we establish the space necessary to account for the observation itself.

A layer must distinguish between:

* What is being held fixed.
* What is allowed to change.
* What belongs inside the space.
* What can be recovered from the space.
* What remains outside the available evidence.

Without those distinctions, the layer is merely a grouping of information.

## 2. The anatomy of a layer

![Two comparable states in a bounded affine layer. The arrow is displacement, not the path.](assets/layer-traversal/01-anatomy.png)

*Two comparable states in a bounded affine layer. The arrow is displacement, not the path.*

| Component | Function |
| --- | --- |
| Referent | The thing being accounted for. |
| Anchor | Establishes the reference against which movement is recovered. |
| Carrier | Contains the admissible elements of the layer. |
| Boundary | Establishes the scope of the observation. |
| A | One observed state. |
| B | Another observed state. |
| r | The recoverable difference between the states. |
| Witness | Evidence establishing a relationship. |
| Address | Identifies where an element or witness can be recovered. |
| Receipt | Records an established movement or relationship. |
| Gate | Names the condition and evidence required for an admissible step. |
| Residue | Accounts for what remains under a specified comparison or projection. |
| Eventuality | The result held fixed while its supporting movement is recovered. |

The layer contains more than the states themselves. It contains the conditions under which those states can legitimately be compared.

## 3. The affine foundation

Within a suitable affine space:

```math
B-A=r
```

The significance is that the displacement does not depend on an arbitrary choice of coordinate origin.

If both states undergo the same translation:

```math
A'=A+t,\qquad B'=B+t
```

Then:

```math
B'-A'=B-A=r
```

The representation has changed, but the displacement has not.

This is foundational to layer traversal because Signal Y is concerned with whether a relationship survives a change of representation.

A thing can be renamed, readdressed, translated, nested or represented differently without necessarily becoming a different thing.

However, that continuity must be established. It cannot simply be assumed because two representations appear similar.

## 4. A relationship becomes a layer

**Nesting** is inclusion when one subspace lies inside another. A containing layer can also carry a record of an inner layer as one addressable object. That record preserves access to the inner layer and its witnesses; it is not the mathematical inclusion itself.

At the foundational level, we have:

```math
(A_0,B_0,r_0)
```

Once that relationship is established, its record can become an object of observation in a containing layer. Here `L₀` names the record of the relationship, not the subspace of points in which the comparison was made.

```math
L_0=(A_0,B_0,r_0)
```

Two established relationships can now be compared:

```math
A_1=L_0,\qquad B_1=L'_0
```

Their comparison establishes another relationship, provided an appropriate comparison operation exists.

The containing layer compares `L₀` and `L′₀` as addressable objects. It does not replace either inner layer with the result of that comparison. Each inner layer retains its own lock and witnesses. If the containing layer uses a different carrier, establish how it represents the inner layer before making a recovery claim.

![An outer layer compares two relationships as objects without losing their retained internal records.](assets/layer-traversal/02-nesting.png)

*An outer layer compares two relationships as objects without losing their retained internal records.*

This allows Signal Y to account for growth without continuously expanding the original problem.

Instead of carrying every internal operation into the next comparison, the established relationship can be treated as a single object with recoverable ancestry.

Nesting is not the destruction of detail. It is the relocation of detail behind a recoverable boundary.

## 5. What is layer traversal?

**Traversal** is a witnessed move within a layer or across layer boundaries. **Recovery** is the work of following retained addresses and witnesses back to an earlier state or an inner subspace while keeping the eventuality fixed. A gate determines whether a particular move or recovery claim is supported.

It is not simply moving from one level to another.

It involves determining what survives the movement, what changes, what becomes inaccessible, and what evidence permits recovery.

There are several forms of traversal.

![Internal, inward, outward, lateral, and backward traversal. A backward trace stops at the first unsupported link.](assets/layer-traversal/03-directions.png)

*Internal, inward, outward, lateral, and backward traversal. A backward trace stops at the first unsupported link.*

### Internal traversal

Movement between states within the same bounded layer. The governing representation remains fixed.

### Inward traversal

Moving from the containing layer into an inner subspace through its retained address to recover internal relationships, dependencies, and witnesses.

### Outward traversal

Making an established inner subspace available as one addressable object in its containing layer. The outer representation need not carry every internal record, but it must retain the link needed to recover any record it claims to preserve.

### Lateral traversal

Changing representations while retaining an established relationship. A move from language to mathematics, for example, needs a witnessed correspondence; it does not require one carrier to contain the other.

### Backward traversal

Holding the eventuality fixed and following established links back toward its source. A backward trace can cross a layer boundary, but it is not an inverse of a projection that discarded witnesses.

These directions can be combined. A traversal may enter a layer, move backward through its ancestry, change representations, and return outward with a newly established relationship.

The ledger accounts for that entire movement.

## 6. The three lattices during traversal

The three lattices must remain distinct. They are not three names for the same operation, nor are they necessarily three successive levels of abstraction.

They provide complementary ways of accounting for a bounded problem.

![Affine structure, exact membership, and residue compatibility account for the same locked referent.](assets/layer-traversal/04-three-lattices.png)

*Affine structure, exact membership, and residue compatibility account for the same locked referent.*

### 6.1 Affine lattice — establish the shape first

The affine lattice establishes the relevant space before unnecessary detail is introduced.

It asks:

What is the relationship? What is being held? What transformations preserve it? What is the smallest suitable space in which the problem can be expressed?

Its operations may include affine span, intersection, containment and projection.

This is why the sequencing is affine first. The shape of the problem must be established before attempting to populate it.

### 6.2 Exact-subset lattice — establish what belongs

Once the relevant space is established, the exact-subset lattice accounts for membership.

It distinguishes what is actually present from what merely could be present.

An element can be compatible with the affine space without being an established member of the exact subset.

This distinction prevents an assistant or computational system from filling a plausible shape with invented evidence.

### 6.3 Residue-cylinder lattice — establish compatibility and remainder

The residue-cylinder lattice accounts for residue information, compatibility and recoverable distinctions under its specified operations.

It determines whether representations agree under the relevant residue conditions and where differences remain.

A residue is not necessarily an error. It may represent a distinction that another representation does not expose.

The three lattices together allow movement without confusing structural compatibility, exact membership and residue compatibility.

## 7. What the ledger actually holds

The ledger is the continuity mechanism of Signal Y.

It does not merely store conclusions. It stores the relationships necessary to account for how conclusions became available.

| Ledger entry | What must remain recoverable |
| --- | --- |
| Observation | What was actually encountered. |
| Referent | What the observation concerns. |
| Boundary | Where the observation begins and ends. |
| Eventuality | What is being held fixed. |
| Layer address | Where the relationship currently resides. |
| Parent address | The address of the containing layer. |
| Source address | Where the evidence originated. |
| Affine lock | The structural conditions being preserved. |
| Exact membership | The elements actually established. |
| Residue conditions | The remaining compatibility obligations. |
| Traversal | How one representation was reached from another. |
| Witness | What establishes the traversal. |
| Receipt | The record of the established operation. |
| Gated obligation | The condition or evidence still required to proceed. |
| Failed traversal | What was attempted and why it did not close. |
| Compression | How detail was nested without destroying recoverability. |
| Verification | Which claims were checked and under what conditions. |

The ledger should preserve the difference between an observation, an inference, a proposed relationship and an established relationship.

Otherwise, repeated traversal gradually converts assumptions into apparent facts.

## 8. Language itself contains layers

Every character, letter, or word can be the starting point of a new observation. In Signal Y, observing it establishes a subspace for that observation: what the mark refers to, what is held fixed, and what can be compared. A character can be observed on its own or as part of a word without those two observations becoming the same.

Take `A`. As a letter, it can be compared with another letter by its shape. In `B − A = r`, it names a source point. Even inside that equation, two uses of `A` need not name the same point: the reference position of a door and the starting value in a ledger belong to different carriers. Same mark, different subspaces. A shared name is not evidence that the referent or the comparison carried over.

Before moving a word or symbol across layers, identify what it refers to in each subspace and what witness connects the two. If that link is missing, keep the crossing gated. The mark alone does not establish an affine carrier or an inclusion between carriers.

Consider the sentence:

The door is ajar.

At the linguistic layer, this is a sentence.

At the observational layer, it describes a state.

At the relational layer, the door’s current position can be compared with another position.

At the geometric layer, that relationship may be represented by an angular displacement.

At the computational layer, that displacement may be represented by a numerical value.

Language

The door is ajar.

Observation

A door occupies a particular position.

Relationship

Closed position compared with observed position.

Geometry

Angular displacement relative to the hinge.

Computation

A measured or encoded angle.

Each layer exposes something different.

But notice what happens when we traverse backward from the numerical representation.

A numerical angle alone does not establish that we are talking about a door. It could represent thousands of other objects.

The ledger must preserve the connection to the original observation.

A representation cannot recover information that was discarded unless that information remains available through another established relationship.

This is why the ledger cannot be reduced to embeddings, summaries, coordinates or mathematical expressions alone.

Words must remain connected to the relationships that gave them meaning.

## 9. Partial entry into a layer

A person does not need to observe the beginning of a movement to begin tracing it.

Suppose a relationship contains:

```math
A_0\rightarrow A_1\rightarrow A_2\rightarrow A_3\rightarrow A_4
```

The first available observation might be `A₃`.

![A₃ is the entry point. A₀ through A₂ are unrecovered; A₃ and A₄ are observed.](assets/layer-traversal/05-partial-entry.png)

*A₃ is the entry point. A₀ through A₂ are unrecovered; A₃ and A₄ are observed.*

The start of the investigation is `A₃`. That does not make `A₃` the beginning of the movement.

This distinction is fundamental to backward solving. The observation establishes where tracing starts, not where existence starts.

The ledger keeps the link to unavailable ancestry gated until sufficient witnesses become available.

It does not invent intermediate states simply to make the history continuous.

## 10. Layer traversal and the orbit

An orbit is not merely repeated movement or a circular path.

Within Signal Y’s established framing, an orbit accounts for a step in which the three lattice relationships come together under the locked referent.

A traversal can contribute to an orbit when the necessary relationships are established.

![The referent stays fixed in both diagrams. A missing witness leaves one connection gated.](assets/layer-traversal/06-orbit.png)

*The referent stays fixed in both diagrams. A missing witness leaves one connection gated.*

If a required connection is missing, that step stays gated and the orbit does not close.

If the referent changes, the ledger must account for that change rather than silently treating the new referent as the original.

If the relationship closes, its orbit can be carried as one addressable object in a containing layer, with its own witnesses still available inside.

This creates the possibility of nested orbits without requiring all lower-level movements to be recomputed.

## 11. Compression and expansion

**Compression** is outward traversal: the containing layer works with one addressable object rather than every operation in the inner subspace.

**Expansion** is inward traversal: follow that address to inspect the retained internal records. An address names where to look; it does not supply a missing witness.

Suppose a layer contains 100 established operations. A containing layer may only need their resulting relationship.

It can carry that relationship as one addressable object.

![One nested ledger object retains access to 100 illustrative receipts.](assets/layer-traversal/07-ledger-object.png)

*One nested ledger object retains access to 100 illustrative receipts.*

<details>
<summary>Expand ledger object L₀: 100 illustrative receipts</summary>

The containing layer carries one result: on this example’s integer carrier, A = 0, B = 100, and r = 100. The original steps are kept at addresses under L₀. The total alone does not recover them.

| Receipt address | A | B | r |
| --- | ---: | ---: | ---: |
| `L0/receipt-001` | 0 | 1 | 1 |
| `L0/receipt-002` | 1 | 2 | 1 |
| … | … | … | … |
| `L0/receipt-100` | 99 | 100 | 1 |

[Inspect all 100 example receipts](assets/layer-traversal/07-example-receipts.tsv). These are demonstration data, not a Tracework run or a proof receipt.

</details>

The containing layer does not need to actively carry every detail.

However, compression must not falsely imply that the underlying operations have been deleted, verified or made reversible.

Recoverability requires actual retained evidence and valid addresses.

This is the distinction between ledger compression and ordinary summarization.

## 12. Layer traversal across programming languages

Consider an operation represented in Lean, Rust and C++.

The language changes. The intended relationship may remain the same.

| Layer | Representation |
| --- | --- |
| Natural language | Describes the intended relationship. |
| Mathematics | Establishes its formal structure. |
| Lean | Expresses definitions, propositions and checked proofs. |
| Rust | Expresses executable operations and state. |
| C++ | Expresses another executable representation. |
| Observatory | Exposes the state, relationships and evidence for inspection. |

The objective is not to make these languages identical.

The objective is to establish an underlying relationship that can be transported between them.

For example, a verified Lean theorem and a Rust implementation are not automatically equivalent because they use the same names. Their correspondence requires its own witness.

This is important for the reconstruction of Tracework.

The kernels should account for their respective lattice operations. Language-specific representations should be bound to those operations through explicit interfaces and correspondence conditions.

The observatory should expose those relationships rather than becoming another independent source of truth.

## 13. Tracework as the traversal mechanism

The architectural distinction is:

| Component | Responsibility |
| --- | --- |
| Signal Y | Relational foundation and ongoing investigation. |
| Affine kernel | Establish and constrain the relevant structure. |
| Exact-subset kernel | Account for established membership. |
| Residue-cylinder kernel | Account for residue operations and compatibility. |
| Ledger | Preserve continuity, ancestry and recoverability. |
| Tracework | Execute and account for traversal. |
| Lean | Formally verify specified mathematical obligations. |
| Observatory | Make the established and unresolved relationships visible. |

![Conceptual Tracework architecture. The three kernels feed the ledger; Lean verification and Observatory inspection have separate roles.](assets/layer-traversal/08-tracework-architecture.png)

*Conceptual Tracework architecture. The three kernels feed the ledger; Lean verification and Observatory inspection have separate roles.*

## 14. How the design lets work loop across layers

A loop crosses layers when a result in one representation raises a question that can only be answered in another. A total may be enough to report a result, but not enough to explain which entries produced it. Signal Y keeps the total fixed as the **eventuality** while the question about its source gets its own bounded layer. That layer can be investigated without changing the result or expanding the original problem to include everything about the source.

The **affine lock** states what is being compared and on which carrier. In one affine carrier, if two witnessed steps meet at the same intermediate state `C`, their displacements compose:

```math
(C-A)+(B-C)=B-A=r
```

The containing layer can use the net displacement without carrying every intermediate step in its working view. But the equation does not recover `C` from `r`. Two paths can produce the same result. **Exact membership** records which witnesses belong to the path under examination. **Residue compatibility** keeps the other paths that still fit after a projection hides a distinction. An **orbit** is one step where those three accounts meet under the same lock. Repeating or revisiting a step does not establish an orbit.

For example, hold the reported total `100`. A run log ties it to `60+40`, but the receipt behind the `40` entry is missing. The sum can be checked in the arithmetic layer. The run log distinguishes this bundle from another sum such as `70+30`. Neither the arithmetic nor the log establishes where that particular `40` came from. The **gate** names the missing receipt and the condition it must meet: it must belong to that exact entry. The gate blocks that claim about the source, not the arithmetic check or the supported trace behind `60`.

This is how the design lets the work move. Follow an address inward to inspect a witness, move laterally by naming what the new representation preserves, and return outward with the relationship that the evidence supports. The ledger keeps those connections so the next pass can resume at the exact question that changed. If the receipt arrives, check it against the gated entry and replay the recovered steps to the same held total. If it does not, carry forward the supported relationship and leave that source gated. There is less room for drift because neither the words nor the format have to re-establish what the result is, which evidence belongs to it, or where the evidence stops.

## 15. Fundamental traversal contracts

A complete traversal system should maintain the following distinctions.

| Contract | Requirement |
| --- | --- |
| Identity | A renamed object is not automatically a new object. |
| Continuity | Every established transition has an accountable relationship. |
| Boundary | Movement cannot silently enlarge the problem. |
| Membership | Possibility is not evidence of presence. |
| Compatibility | Agreement under one representation does not establish complete equivalence. |
| Ancestry | A nested object retains its recoverable origins. |
| Recovery | Information loss must be explicitly accounted for. |
| Composition | Established traversals may be composed when their interfaces and conditions agree. |
| Verification | A claim cannot inherit verification merely through proximity to a verified claim. |
| Gating | Stop at a link whose required witness is missing; record what would permit traversal. |
| Growth | New layers can be established without rewriting established ancestry. |
| Independence | Changing the representation does not silently change the held problem. |

These are proposed ledger-level contracts. Their formal implementation and verification must be established individually.

## 16. The root relationship

The larger purpose of layer traversal is to investigate how far relational simplification can go.

If a relationship can be established within a bounded affine space, and that relationship can be preserved while changing representations, then the original problem does not necessarily need to be solved again in every representation.

The work shifts toward establishing the correspondence.

This is what makes layers useful.

A layer allows the problem to remain bounded.

Traversal allows the representation to change.

Nesting lets the containing layer use an inner subspace without replacing its internal relationships.

The ledger allows the movement to remain recoverable.

Tracework makes that movement executable.

The observatory makes it inspectable.

The objective is not to carry everything everywhere. It is to carry what is necessary, preserve access to what established it, and account for what changes during movement.

## Ledger status

This is a conceptual consolidation of Signal Y’s established direction, James’s terminology, the three-lattice architecture and the current Tracework reconstruction.

The traversal directions and ledger contracts are proposed descriptions. They are not claims that the current source implements each contract or that Lean has checked it.

The root investigation is ongoing. Establishing particular affine representations and verified traversals does not establish that every possible relationship admits such a representation.

## Repository references

- [Formal architecture](ARCHITECTURE.md) and [maps between the three lattices](SignalY/ThreeLatticeSequence.lean)
- [Standalone Signal Y prompt](SIGNAL-Y.md)
- [Proof manuscript](publications/SignalY.pdf) and [reading edition](publications/SignalY-Reading-Edition.pdf)
- [Evidence index](publications/READING-EDITION-EVIDENCE.md) and [verification record](VERIFICATION.md)
- [Historical artifacts](historical-artifacts/README.md) and [AI-side historical account](historical-artifacts/Signal-Y-The-AI-Side-Historical-Account.md)
- [MIT license](LICENSE) for software and proof sources; [manuscript license](publications/README.md#license)

A claim appearing in a PDF is not necessarily admitted by the public Lean build. Rust regressions are not a proof of Lean–Rust equivalence.
