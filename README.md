# Signal Y: Stable, Transforming Discrete Balls

Signal Y keeps an affine relation recoverable through three lattice checks: affine, exact-subset, and residue-cylinder. A **discrete ball** is one construction built on that foundation: the anchors reachable from a pinned lock within a finite move budget. Changing the permitted moves can change the ball; changing the representation can merge distinct states. The displacement stays pinned at the source, and the retained witnesses determine whether a new view can be traced back to it.

## Start here: one relation, five stops

1. **[Lock a relation](#build-a-ball-around-a-locked-relation).** Start with two points and their displacement, B - A = r. A move budget gives a discrete ball of reachable anchors.
2. **[Move the pair in the three-pane viewer](tools/proof-view/DISCRETE-REFERENT-BALLS.md).** On Windows, state what you want to track and enter your own integers. Lean checks the displacement before and after one common shift. It does not check membership or residues here.
3. **[Project the movement](#one-ball-two-movement-rules), then [replay exact recovery](tools/proof-view/LAYER-EVIDENCE.md).** Two right steps and one left step can give the same ternary address. In a separate checked ternary case, source 4 is admitted and same-parent source 13 is rejected. A matching projection is not a source witness.
4. **[Follow the lock into the Buckyball fold](BUCKYBALL.md).** The ideal C60 cage gives a different geometry. See what the affine fold preserves and why a projected coordinate still cannot identify a corner on its own.
5. **[Read the manuscript and follow the evidence](publications/README.md).** Choose the 59-page R82 reading edition or the 519-page R130 proof draft. In R130, [physical page 2](publications/SignalY.pdf#page=2) is the reader guide and [physical page 79](publications/SignalY.pdf#page=79) gives the discrete-ball construction. [Verification notes](VERIFICATION.md) separate public replays, standalone Lean checks, and historical build results.

For the expansion diagram and standalone Lean commands, use the [discrete-ball guide](BALL-GRAPH.md). For the formal structure, use [Architecture](ARCHITECTURE.md).

## Build a ball around a locked relation

In a shared affine carrier, lock a displacement: `B - A = r`. Represent a state of that lock by the pair `(a, a + r)`, with `a` as the anchor. An allowed step `s` moves both endpoints: `(a, a + r) → (a + s, a + s + r)`. At the new anchor the difference is still `r`.

Fix a starting anchor `a₀`, a set `S` of permitted displacements, and a budget of `t` steps. Draw an edge `a → a + s` for each `s` in `S`. The graph is undirected when every step has its reverse in `S` (`S = −S`). In this movement graph `G`, an anchor `a` belongs to **Ball_t(a₀)** exactly when there is a permitted walk from `a₀` to `a` of length at most `t`. Equivalently, `d_G(a₀, a) ≤ t`, where `d_G` is shortest-walk length. The empty walk includes `a₀`.

**Reachable is not yet admitted.** Each reachable anchor gives a candidate pair `(a, a + r)`. To admit it, all three lattice accounts must agree under the same lock:

- **Affine:** The carrier and displacement agree with `r`.
- **Exact-subset:** A witness establishes the particular member or path.
- **Residue-cylinder:** The record says what projection preserves and which alternatives remain compatible.

An endpoint without the required witness stays a candidate. It cannot stand in for the path or source that produced the observation.

**Lean entry points:** [locked displacement on ternary pairs](SignalY/AffineTranslationMovement.lean) (`movementPair_displacement`), [exact source and index evidence along a checked path](SignalY/AffinePathWitness.lean) (`path_source_iff`, `final_locked_and_indexed`), and [reach and budget under projection in the balanced-growth audit](AuditAffineBalancedGrowth.lean) (`reach_project`, `least_budget_project`). These check pieces of the construction under their own hypotheses; the audit’s affine-closure horizon is not the graph distance in the example below.

A **discrete ball** here is a graph-distance ball: the anchors reachable within a step budget. In a geometric *ball intersection graph*, the balls are vertices and intersections are edges. A **flat** is the affine subspace that scopes a comparison; a discrete ball is the part reachable under a specified budget and need not itself be a flat.

## One ball, two movement rules

Start at `(0,0)` and allow one step left, right, up, or down. Keep the same locked `r` for all anchor pairs. The integer and ternary coordinates give different reachable sets:

| Move budget | Integer plane | Ternary plane (mod 3) |
| ---: | ---: | ---: |
| 0 | 1 | 1 |
| 1 | 5 | 5 |
| 2 | 13 | 9 |
| 3 | 25 | 9 |

**Why it caps at nine.** Each of the two coordinates is taken modulo 3, so each has three values: `0`, `1`, or `2` (the same residue as `−1`). That gives `3 × 3 = 9` possible anchors. Starting at the origin, one step reaches the four nonzero axis points; two steps reach the four points with both coordinates nonzero. So radius 2 includes all nine, and increasing the budget cannot add another anchor. The [Lean check](verification/mathlib/NeighborhoodGrowth.lean) is `ternary_plane_saturates_at_two`.

Here nine is a **count**, not the modulus: this is two coordinates modulo 3, not one coordinate modulo 9. A single coordinate modulo 9 also has nine residues, but the additions differ. In the ternary plane, repeating any nonzero displacement three times returns to the starting point. In the cyclic mod‑9 system, repeatedly adding 1 returns to the starting point for the first time after nine steps. The same number of addresses does not make the movements interchangeable. Add a third ternary coordinate and the cap becomes `3 × 3 × 3 = 27`.

On the integer plane, `(2,0)` takes two right steps. Reduce mod 3 and it has the same address as `(-1,0)`, which is one left step from the origin. Every bounded ternary walk from the origin lifts step for step to an integer walk of the same length. The shortest route to its projected endpoint may be shorter; it does not tell you which integer walk occurred.

## How the construction keeps going

**Increase the rank.** Append a zero coordinate to each endpoint, the starting anchor, and the locked displacement. Every old signed-basis walk lifts with the same length. Projecting back drops the added coordinate and recovers the embedded states and walks; newer paths that use the added axis need their own witnesses. Each added ternary coordinate gives three choices, so the full carriers have `3, 9, 27, 81, 243, ...` anchors as rank increases. For any finite rank `n`, exactly `C(n,j) × 2^j` addresses have shortest distance `j` from the origin: choose the `j` coordinates that move, then choose one of two nonzero values in each. A radius-`t` ball sums those sphere sizes for `j = 0` through `min(t,n)`. The fixed rank-`n` ball first reaches all `3^n` anchors at radius `n`. The rank has no upper bound.

The zero-extension chain can continue indefinitely. Its union is the space of ternary addresses with **finite support**: each address has only finitely many nonzero coordinates, but there is no common bound on how many it can have or how far out they can occur. This is a union of finite-rank stages, not one finite ball containing every address.

**Increase the radius.** On a fixed integer line with steps `+1` and `−1`, radius `t` contains the anchors from `−t` through `t`, so it has `2t+1` anchors. Every larger radius adds anchors. The union over all finite budgets is the whole integer line, and the pair at each anchor still has displacement `r`.

## What stays stable and what transforms

| When you… | What changes | What stays recoverable |
| --- | --- | --- |
| **Translate the starting anchor** | The ball moves as a whole for a fixed translation-invariant step rule. | The move budget, the correspondence between paths, and `B - A = r` under the common shift. |
| **Raise the step budget** | More anchors may enter the ball. | The graph and its shortest-path distances stay the same. |
| **Add permitted moves** | New anchors may become reachable and existing distances may shorten. | Old checked paths remain valid under the expanded rule, and the originating displacement stays fixed. |
| **Project or change representation** | Different anchors or paths can merge. Under `f(x) = Mx + u`, the new displacement is `Mr`, which can lose components. | The original relation is recoverable only when the retained evidence distinguishes it from every remaining candidate. |
| **Nest a checked ball in a larger construction** | The outer construction treats the checked ball as an input. | The lock, exact membership and path witnesses, and residue conditions remain available for tracing back. If a required witness is absent, the proposed handoff stays gated. |

The same three checks govern admission after a transform. A new representation must not silently replace the original witness.

## What is verified

The [manuscript’s neighborhood construction](publications/SignalY.pdf#page=79) specifies the movement rules; the [verification record](VERIFICATION.md) distinguishes published Lean declarations, executable tests, and replay receipts. The [checked public recovery case](tools/proof-view/LAYER-EVIDENCE.md) admits source 4 and rejects same-parent source 13. The local Lean checks for the discrete-ball examples cover bounded walks, projection, rank-two counts, and the shortest-path and sphere-count formulas in every finite ternary rank. The public Lean sources verify the linked components under their own hypotheses. The local discrete-ball checks are separate; the released public build does not verify the full construction as one integrated contract. Neither the fixed-rule examples nor a preserved displacement establish the behavior of arbitrary evolving graphs, and proof coverage of the manuscript is partial.

- [Formal architecture](ARCHITECTURE.md)
- [Nested Relations Through Quantum Geometry: reader path](publications/SignalY.pdf#page=2)
- [Standalone derivation and verification method](SIGNAL-Y.md)

## Core observational unit

Two distinguishable states and the relation between them form the observational unit (A/B/R). Capital $R$ names the observed relation; lowercase $r$ names the displacement in an affine comparison. If you enter at $B$, that is the start of the investigation, not necessarily the start of the movement. An earlier state $A$ needs a witness that ties it to this result.

<a name="when-a-layer-forms"></a>

### When a step through a flat is admitted

Signal Y follows one relational structure through three unfoldings. The **three relational manifolds** are the affine, exact-subset, and residue-cylinder unfoldings of the same structure. What changes is what each unfolding exposes; the locked relation to the same referent is what connects them.

Here *relational manifold* names an unfolding of that structure. The term does not assert that the three lattices have a smooth-manifold structure.

Each incoming record is accounted for through all three lattices under the same lock:

| Lattice | What it establishes or retains |
| --- | --- |
| **Affine** | The shared carrier, the displacement, and any affine flat containing the comparison. |
| **Exact-subset** | Which source or composition the retained witness establishes. |
| **Residue-cylinder** | The fiber of compatible candidates after projection and what the visible result no longer distinguishes. |

The three lattices must agree under the same locked relation before a step through a bounded flat is admitted. The affine geometry gives the flat; the exact witness establishes the move; the residue tracks which alternatives still fit. If required evidence is missing, the step stays **gated**. Keep the existing record, the compatible candidates, and the missing condition. This does not erase any previously admitted step.

**Flat and fiber.** A **flat** is an affine subspace, written $p+V$ in coordinates, where $V$ is a linear space of directions. A **fiber** is the set of inputs that give one specified output. For an affine map $P(x)=Mx+t$, a nonempty fiber through $p$ is the flat $p+\ker M$: $P(x)=P(p)$ exactly when $M(x-p)=0$. An empty fiber supplies no candidate. The [affine-fiber formalization](SignalY/GlobalAffineFiber.lean) expresses the corresponding recovery through a common-kernel correction for a bundle of additive observations.

In $\mathbb{F}_3^2$, fix $A=(0,0)$ and let $P(x,y)=x$. The observed first coordinate $1$ has fiber `{(1,0), (1,1), (1,2)}`. This is also the flat `x = 1`: start at `(1,0)` and add any scalar multiple of `(0,1)`. As residue, it is the set of candidate displacements still compatible with the observation. Exact membership requires a witness for the actual move: if the witness establishes $(1,2)$, the other two still fit the projection but cannot take its place. The ledger binds the locked move and its witnesses to the flat and its compatibility conditions. The flat and fiber can be the same point set without identifying the witnessed move. The [public replay](tools/proof-view/LAYER-EVIDENCE.md) exercises this distinction in a separate, pinned ternary-word case: source 4 is admitted and same-parent source 13 is refused.

### From one displacement to every finite dimension

On the affine line over $\mathbb{F}_3$, the three displacements $0,1,2$ act as translations $x\mapsto x+r$, with $r=0$ the identity. [Galois's 1830 *Sur la théorie des nombres*](https://rcin.org.pl/Content/71219/PDF/WA35_13871_5162_Aeuvres.pdf#page=31) is historical context for finite fields, not a source for Signal Y's recovery rule.

In the finite ternary model, the step from $n$ to $n+1$ pairs an $n$-coordinate displacement with the displacement of one added coordinate. The recovery code uses the same product structure: a zero-width word has one state, and a word of width $n+1$ consists of one ternary digit and a word of width $n$. For an affine map $f(x)=Mx+t$ in this model, Lean checks $f(B)-f(A)=M(B-A)$ for arbitrary finite $n$. The shift $t$ cancels. The matrix $M$ can merge different displacements, so the projected result may need a separate witness to identify the source. Extending the ternary construction does not make every projection reversible or give every observation an affine model.

Separate machine-checked results: [displacement under affine evaluation](AuditTernaryKernel.lean) (`eval_displacement`), [affine composition](AuditTernaryGroup.lean) (`compose_eval`), [full-width recovery and projected residue](SignalY/Recovery.lean) (`recover`, `connected_parent`), [orbit recovery with the rule and origin retained](AuditTernaryDigitOrbit.lean) (`digit_orbit_recover`), and [exact nested handoff](SignalY/ProofViewNestedGate.lean) (`join_iff`, `chain_keeps_origin`).

<details>
<summary>Detailed ledger: observations, affine structure, and the three lattices</summary>

<a name="1-what-is-a-layer"></a>

### 1. What is a flat?

A **bounded flat** is an affine subspace used to scope a comparison under a locked displacement, `B - A = r`. Drawing the candidate geometry does not admit a move through it. Admission requires the three lattice accounts and the required witnesses.

The flat describes which points can be compared; it does not specify a time step, a level of complexity, or a programming language.

The boundary fixes the scope of the observation, not a metric bound. A flat is closed under affine combinations; an arbitrary subset of a flat need not be a flat. **Collision** means that the three accounts agree under the lock. It is not a set intersection of three lattices. The ledger retains addresses for the flat, its lock, and its witnesses. An address alone does not establish inclusion or admission.

A **gate** names the invariant and the evidence required for a step. If a first step fails, no admission is recorded for the candidate flat. If a later traversal fails, the earlier accepted record remains intact. In either case, keep the evidence already established and record what is missing.

Set a candidate boundary to control the size of the problem. The collision must close within that scope; resemblance to another case is not a reason to add states or witnesses.

The record for an admitted step must distinguish between:

* What is being held fixed.
* What is allowed to change.
* What belongs inside the space.
* What can be recovered from the space.
* What remains outside the available evidence.

These distinctions specify what a candidate must account for. The step through the candidate flat is admitted only at closure.

<a name="2-the-anatomy-of-a-layer"></a>

### 2. The anatomy of a flat

![Two comparable states in a bounded affine flat. The arrow is displacement, not the path.](assets/layer-traversal/01-anatomy.png)

*Two comparable states in a bounded affine flat. The arrow is displacement, not the path.*

| Component | Function |
| --- | --- |
| Referent | The thing being accounted for. |
| Anchor | Establishes the reference against which movement is recovered. |
| Carrier | Contains the admissible elements of the flat. |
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

The flat contains the states. The ledger records the conditions under which those states can legitimately be compared.

### 3. The affine foundation

Affine geometry studies what affine isomorphisms preserve: incidence, parallel directions, and affine combinations. An affine space has a vector space of translations acting freely and transitively: for points `A` and `B`, exactly one vector `r` moves `A` to `B`. That is what `B - A = r` means. No origin has to be chosen.

```math
(B+t)-(A+t)=B-A,\qquad f(B)-f(A)=M(B-A)\quad\text{for }f(x)=Mx+t.
```

A common translation leaves `r` unchanged. Under a general affine map the shift still cancels, but the linear part `M` transports the displacement; it can also erase components when it has a kernel. For a given image, recovery from that image alone requires exactly one compatible candidate. To guarantee recovery for every image of a given candidate set, `M` must be injective on that set. If several candidates remain, a witness must distinguish the original. The finite ternary case is checked in [`eval_displacement`](AuditTernaryKernel.lean).

A flat is a nonempty affine subspace: it is closed under finite affine combinations whose coefficients sum to `1`. The flats, ordered by inclusion with the empty set adjoined, form a complete lattice. The meet is the intersection, including the empty set for disjoint flats; the join is the affine hull of their union. This is the geometry of the carrier, not the evidence that a particular move occurred. Over the reals, an ordered non-collinear triple and its image determine a unique affine isomorphism of the plane when the image triple is also non-collinear. That affine-frame fact is distinct from the [fundamental theorem of affine geometry](https://revista-em.unex.es/index.php/EM/article/view/2605-5686.38.2.221), which identifies line-preserving bijections of real affine space in dimension at least two as affine isomorphisms.

#### Projective completion: parallelism becomes incidence

Over a field, an affine space sits in its projective completion as the patch `w != 0` in homogeneous coordinates `[x:w]`. Deleting `w = 0`, the hyperplane at infinity, recovers the affine patch. Each parallel direction gives one point at infinity. A `k`-dimensional affine flat completes to a projective `k`-dimensional subspace; for `k >= 1`, its intersection with `w = 0` has dimension `k - 1`. Parallel affine hyperplanes share that ideal subspace. In a projective plane, any two distinct lines meet. In higher dimensions, skew lines can still be disjoint.

The projective subspaces, including the empty subspace, form a complete, atomistic, modular lattice under intersection and projective span. Affine flats correspond to the projective subspaces not contained at infinity, with a bottom element for the empty affine flat. If two completed flats meet only at infinity, their affine meet is empty. The projective incidence survives the deletion as parallelism; modularity does not in general carry to the affine lattice.

The [fundamental theorem of projective geometry](https://arxiv.org/abs/2204.10594) identifies line-preserving bijections of projective spaces of dimension at least two over division rings with maps induced by semilinear isomorphisms. If such a map preserves the hyperplane at infinity, its restriction is an affine-semilinear isomorphism, affine-linear when there is no scalar twist. Over a field, an invertible affine-linear map `x -> Mx + t` extends to a projective-linear map `[x:w] -> [Mx + wt:w]` that preserves the ideal hyperplane. A singular affine map is not a projective automorphism.

For Signal Y, passing to homogeneous coordinates in the same patch does not lose a point: normalize to `w = 1` to recover its affine coordinates. Keeping only an ideal direction is different. Over the ternary field, the parallel lines `x = 0` and `x = 1` meet at the same ideal point `[0:1:0]`. The displacements `(0,1)` and `(0,2)` also have that same projective direction. The ideal point records their shared direction, not their signed displacement, the line used, or the originating endpoints. The geometry specifies the comparison; exact recovery still needs the information that was dropped. This projective discussion is mathematical background, not a claim that the repository machine-checks the projective theorems.

#### Projective duality: read the same incidence in reverse

In a projective plane the incidence axioms are symmetric in points and lines. A line containing three points becomes a point common to three lines. This turns collinearity into concurrency, as in the classical pairing of Pascal's and Brianchon's theorems. In projective dimension `n`, a `k`-dimensional subspace corresponds to one of dimension `n - k - 1` in the dual space. Points correspond to hyperplanes; lines correspond to lines only in projective dimension three.

For a finite-dimensional vector space `V` over a field, the annihilator of `U` is the subspace of `V*` consisting of the linear functionals that vanish on `U`. It has codimension `dim U` in `V*`. Inclusion reverses, intersection and span exchange roles, and taking the second annihilator in `V**` recovers `U` under the natural identification with `V`. This gives a correspondence with the *dual* projective space. A **correlation** is an incidence-reversing correspondence within the same projective space; an involutive correlation is a [**polarity**](https://doi.org/10.4153/CJM-1965-032-6). A nondegenerate symmetric bilinear form is one way to identify `V` with `V*` so the correspondence is a polarity. Over a division ring, left and right scalar actions have to be distinguished: dualizing can pass to the opposite division ring, and an internal correlation requires a suitable identification. The finite-dimensional annihilator statement does not assert the same correspondence for all subspaces of an infinite-dimensional algebraic dual.

Return to the two ternary lines `x = 0` and `x = 1`. Their projective equations are `x = 0` and `x - w = 0`, so their dual points, written as coefficient triples, are `[1:0:0]` and `[1:0:2]`. Both lie on the dual line of the ideal point `[0:1:0]`: the middle coefficient is zero. The two lines remain distinguishable when their two dual points are retained. Keeping only the common dual line still cannot say which original line was used.

The chosen hyperplane at infinity becomes a **distinguished point** in the dual space. Thus the full point–hyperplane interchange is not a symmetry of the same affine patch. For Signal Y, duality can give an invertible change of representation of the *full incidence record*. It does not undo an earlier projection that already dropped the witness to the locked move. This is classical background, not a new Lean verification claim.

<a name="4-a-relationship-can-become-an-input-to-another-layer"></a>

### 4. A relationship can become an input to another flat

**Nesting** is inclusion when one subspace lies inside another. A containing flat can also carry a record of an inner flat as one addressable object. That record preserves access to the inner flat and its witnesses; it is not the mathematical inclusion itself.

At the foundational level, we have:

```math
(A_0,B_0,r_0)
```

Once that relationship is established, its record can become an object of a new comparison. Here `L0` names the record, not the subspace of points in which the comparison was made. A comparison between records supplies a candidate relation for a containing flat; that flat still needs its own three-lattice closure.

```math
L_0=(A_0,B_0,r_0)
```

Two established relationships can now be compared:

```math
A_1=L_0,\qquad B_1=L'_0
```

Their comparison establishes another relationship, provided an appropriate comparison operation exists.

The containing flat compares `L₀` and `L′₀` as addressable objects. It does not replace either inner flat with the result of that comparison. Each inner flat retains its own lock and witnesses. If the containing flat uses a different carrier, establish how it represents the inner flat before making a recovery claim.

![An outer flat compares two relationships as objects without losing their retained internal records.](assets/layer-traversal/02-nesting.png)

*An outer flat compares two relationships as objects without losing their retained internal records.*

This allows Signal Y to account for growth without continuously expanding the original problem.

Instead of carrying every internal operation into the next comparison, the established relationship can be treated as a single object with recoverable ancestry.

Nesting is not the destruction of detail. It is the relocation of detail behind a recoverable boundary.

### 6. The three lattices during traversal

The three lattices must remain distinct. They are not three names for the same operation, nor are they necessarily three successive levels of abstraction.

Each lattice answers a different question about the same locked relation. Their collision closes only when the affine shape, witnessed membership, and residue conditions account for that relation together.

![Affine structure, exact membership, and residue compatibility account for the same locked referent.](assets/layer-traversal/04-three-lattices.png)

*Affine structure, exact membership, and residue compatibility account for the same locked referent.*

#### 6.1 Affine lattice — establish the shape first

The affine lattice establishes the candidate shape before unnecessary detail is introduced. An affine carrier or span alone does not establish an admissible step.

It asks:

What is the relationship? What is being held? What transformations preserve it? What is the smallest suitable space in which the problem can be expressed?

Its operations may include affine span, intersection, containment and projection.

This is why the sequencing is affine first: establish what can be compared before deciding what has actually been witnessed.

#### 6.2 Exact-subset lattice — establish what belongs

Within the candidate shape, the exact-subset lattice accounts for membership. It does not assume the collision has already closed.

It distinguishes what is actually present from what merely could be present.

An element can be compatible with the affine space without being an established member of the exact subset.

This distinction prevents an assistant or computational system from filling a plausible shape with invented evidence.

#### 6.3 Residue-cylinder lattice — establish compatibility and remainder

The residue-cylinder lattice accounts for residue information, compatibility and recoverable distinctions under its specified operations.

It determines whether representations agree under the relevant residue conditions and where differences remain.

A residue is not necessarily an error. It may represent a distinction that another representation does not expose.

The collision closes only when each account supports the same locked step. A compatible residue cannot stand in for an exact witness, and a valid displacement cannot stand in for either. Closure admits the step through the bounded flat; a missing required connection leaves it gated.

</details>

## Traversal operations

The framework uses the following operations to retain witnesses and recover a sequence:

- **Recording evidence:** Keep the original input, its representation, and the evidence connecting them. A record can be retained even when it does not establish a flat.
- **Nesting and bundling:** Containing or grouping structures while retaining their internal identity and distinctions. Compression changes what the outer flat carries directly; it does not delete what is needed to recover the nested structure.
- **Bounding and gating:** Set the scope for a proposed flat and name the evidence required to close it. For an existing flat, gate any proposed traversal on the evidence it requires. A gated attempt remains available for inspection.
- **Tracing and recovery:** Retaining transitions, corrections, and evidence so an eventuality can be investigated backward. Recovery is not undoing. If several histories fit the held result, sufficient witnesses are needed to distinguish the actual one.
- **Auditing:** Comparing states against retained evidence to distinguish what remained invariant, what changed, what was introduced, and what remains unresolved.

These operations are recursive: any component can itself become an object of observation.

<details>
<summary>Detailed ledger: traversal, witnesses, orbits, and contracts</summary>

<a name="5-what-is-layer-traversal"></a>

### 5. What is flat traversal?

**Traversal** is a witnessed move within a flat or across flat boundaries. **Recovery** is the work of following retained addresses and witnesses back to an earlier state or an inner subspace while keeping the eventuality fixed. A gate determines whether a particular move or recovery claim is supported.

It is not simply moving from one level to another.

It involves determining what survives the movement, what changes, what becomes inaccessible, and what evidence permits recovery.

There are several forms of traversal.

![Internal, inward, outward, lateral, and backward traversal. A backward trace stops at the first unsupported link.](assets/layer-traversal/03-directions.png)

*Internal, inward, outward, lateral, and backward traversal. A backward trace stops at the first unsupported link.*

#### Internal traversal

Movement between states within the same bounded flat. The governing representation remains fixed.

#### Inward traversal

Moving from the containing flat into an inner subspace through its retained address to recover internal relationships, dependencies, and witnesses.

#### Outward traversal

Making an established inner subspace available as one addressable object in its containing flat. The outer representation need not carry every internal record, but it must retain the link needed to recover any record it claims to preserve.

#### Lateral traversal

Changing representations while retaining an established relationship. A move from language to mathematics, for example, needs a witnessed correspondence; it does not require one carrier to contain the other.

#### Backward traversal

Holding the eventuality fixed and following established links back toward its source. A backward trace can cross a flat boundary, but it is not an inverse of a projection that discarded witnesses.

These directions can be combined. A traversal may enter a flat, move backward through its ancestry, change representations, and return outward with a newly established relationship.

The ledger accounts for that entire movement.

### 7. What the ledger actually holds

The ledger is the continuity mechanism of Signal Y.

It does not merely store conclusions. It stores the relationships necessary to account for how conclusions became available.

| Ledger entry | What must remain recoverable |
| --- | --- |
| Observation | What was actually encountered. |
| Referent | What the observation concerns. |
| Boundary | Where the observation begins and ends. |
| Eventuality | What is being held fixed. |
| Flat address | Where the relationship currently resides. |
| Parent address | The address of the containing flat. |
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

<a name="9-partial-entry-into-a-layer"></a>

### 9. Partial entry into a flat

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

<a name="10-layer-traversal-and-the-orbit"></a>

### 10. Flat traversal and the orbit

An orbit is not merely repeated movement or a circular path.

An **orbit** is a step in which the three lattice accounts are brought together under one locked relation. They collide over the same step, not over whichever observations happen to share a label or result.

When the collision closes, the orbit records the admitted step through the bounded flat and the evidence that supports it.

![The referent stays fixed in both diagrams. A missing witness leaves one connection gated.](assets/layer-traversal/06-orbit.png)

*The referent stays fixed in both diagrams. A missing witness leaves one connection gated.*

If a required connection is missing, the step stays gated, the orbit does not close, and no new subspace is created. The offered pins and the missing obligation remain available.

If the referent changes, the ledger must account for that change rather than silently treating the new referent as the original.

A closed orbit can be carried as one addressable object in a containing flat, with its own witnesses still available. Using that object in a new comparison does not close the outer collision on its own.

This creates the possibility of nested orbits without requiring all lower-level movements to be recomputed.

### 11. Compression and expansion

**Compression** is outward traversal: the containing flat works with one addressable object rather than every operation in the inner subspace.

**Expansion** is inward traversal: follow that address to inspect the retained internal records. An address names where to look; it does not supply a missing witness.

Suppose a flat contains 100 established operations. A containing flat may only need their resulting relationship.

It can carry that relationship as one addressable object.

![One nested ledger object retains access to 100 illustrative receipts.](assets/layer-traversal/07-ledger-object.png)

*One nested ledger object retains access to 100 illustrative receipts.*

<details>
<summary>Expand ledger object L₀: 100 illustrative receipts</summary>

The containing flat carries one result: on this example’s integer carrier, A = 0, B = 100, and r = 100. The original steps are kept at addresses under L₀. The total alone does not recover them.

| Receipt address | A | B | r |
| --- | ---: | ---: | ---: |
| `L0/receipt-001` | 0 | 1 | 1 |
| `L0/receipt-002` | 1 | 2 | 1 |
| … | … | … | … |
| `L0/receipt-100` | 99 | 100 | 1 |

[Inspect all 100 example receipts](assets/layer-traversal/07-example-receipts.tsv). These are demonstration data, not a Tracework run or a proof receipt.

</details>

The containing flat does not need to actively carry every detail.

However, compression must not falsely imply that the underlying operations have been deleted, verified or made reversible.

Recoverability requires actual retained evidence and valid addresses.

This is the distinction between ledger compression and ordinary summarization.

### 15. Fundamental traversal contracts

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
| Growth | New steps through nested flats require their own witnesses without rewriting established ancestry. |
| Independence | Changing the representation does not silently change the held problem. |

These are proposed ledger-level contracts. Their formal implementation and verification must be established individually.

</details>

<a name="regulation-between-layers"></a>

## Composing moves across flats

<details>
<summary>Detailed ledger: looping without replacing the held result</summary>

<a name="14-how-the-design-lets-work-loop-across-layers"></a>

### 14. How the design lets work loop across flats

A loop crosses flats when a result in one representation raises a question that can only be answered in another. A total may be enough to report a result, but not enough to explain which entries produced it. Signal Y keeps the total fixed as the **eventuality** and bounds the candidate comparison around its source. The proposed step to the source is admitted only if the three lattices close that comparison under the lock. Until then, keep the question and supporting evidence without changing the result.

The **affine lock** states what is being compared and on which carrier. In one affine carrier, if two witnessed steps meet at the same intermediate state `C`, their displacements compose:

```math
(C-A)+(B-C)=B-A=r
```

The containing flat can use the net displacement without carrying every intermediate step in its working view. But the equation does not recover `C` from `r`. Two paths can produce the same result. **Exact membership** records which witnesses belong to the path under examination. **Residue compatibility** keeps the other paths that still fit after a projection hides a distinction. An **orbit** is one step where those three accounts meet under the same lock. Repeating or revisiting a step does not establish an orbit.

For example, hold the reported total `100`. A run log ties it to `60+40`, but the receipt behind the `40` entry is missing. The arithmetic checks out, and the run log distinguishes this bundle from `70+30`. Neither establishes where that particular `40` came from. The **gate** names the missing receipt: it must belong to that exact entry. The collision for the source of `40` does not close, so that step is not admitted. The arithmetic and the supported trace behind `60` remain intact.

This is how the design lets the work move. Follow an address inward to inspect a witness, move laterally by naming what the new representation preserves, and return outward with the relationship that the evidence supports. The ledger keeps those connections so the next pass can resume at the exact question that changed. If the receipt arrives, check it against the gated entry and replay the recovered steps to the same held total. If it does not, carry forward the supported relationship and leave that source gated. There is less room for drift because neither the words nor the format have to re-establish what the result is, which evidence belongs to it, or where the evidence stops.

</details>

## Proof scope and limitations

**Design premise.** Signal Y proposes that the same relational structure unfolds recursively throughout reality. An established relation can itself become the referent of another comparison. At each step the same three unfoldings apply: affine, exact-subset, and residue-cylinder. Three describes how the structure unfolds, not how many times it can unfold. The Lean results establish specified constructions and recovery conditions; they do not establish that every relation in reality is covered.

A checked affine construction does not establish that every relation admits an affine model. Verification covers only the stated carriers, operations, and recovery hypotheses.

<a name="proof-layers-and-the-academic-review-gate"></a>

### Proof contexts and the academic review gate

These proof contexts are distinct settings in which an obligation about the same held result can be examined. The headings identify kinds of evidence, not claims that all their gates have closed. To carry a result between them, start at the claim, work backward to the exact statement and its witnesses, and stop at the missing correspondence. A Lean check does not close an implementation, manuscript, or independent-review gate by itself.

<details>
<summary>Follow a result through the observational, mathematical, executable, publication, and academic contexts</summary>

#### 1. Observation and provenance: What was actually retained?

Hold the result $B$ fixed. Identify the record where it was observed and keep its address, boundary, and any exact witnesses. Distinguish an original artifact from a later description or interpretation of it. If two compatible histories can produce $B$, neither becomes the original history simply because it fits.

#### 2. Mathematical statement: What could be recovered, and under which conditions?

In an affine carrier, translating $A$ and $B$ together leaves $r$ unchanged. That invariance does not identify the original $A$ from a projection that merges sources. The [projection boundary](SignalY/ProjectionBoundary.lean) makes the distinction exact: the width-two ternary words decoded from $0$ and $3$ are distinct, but both truncate to the same width-one parent. The common parent is in both projected images. It is not the projection of a shared member of the two original singleton sets, because those sets are disjoint. Recovering the source therefore requires something the parent alone does not retain.

A positive recovery case has a different gate. For [`recover_relation`](SignalY/RelationRecovery.lean), if the two encodings $f$ and $g$ are injective, the transported relation at $\bigl(f(a),g(b)\bigr)$ holds exactly when the original relation holds at $(a,b)$. In the backward direction, a witness to the transported relation supplies some $a'$ and $b'$ with $f(a')=f(a)$ and $g(b')=g(b)$. Injectivity identifies them with $a$ and $b$. Without that hypothesis, those equal images do not identify the original pair, just as the common ternary parent does not identify its source. Affine structure, exact membership, and residue compatibility have distinct roles in this comparison; the [three-lattice sequence](SignalY/ThreeLatticeSequence.lean) states specific conditions under which their accounts agree.

#### 3. Lean proof and trust: Which exact statement was checked?

Lean checks declarations against their stated types, hypotheses, and dependencies. In the [three-lattice sequence](SignalY/ThreeLatticeSequence.lean), `advance_locked` proves that the modeled advance retains the root relation. `affine_locked_repeat` also establishes alignment with a target predicate after two advances, under the stated closure and source conditions. These checks support specific parts of the sequence. They do not certify a general flat-formation theorem for every observation.

Use the declaration and its [audit](Audit.lean), toolchain, source revision, and axiom report to identify what was checked. A successful build establishes the checked targets at that state. It does not by itself establish that all declarations are axiom-free or kernel-only; the [verification record](VERIFICATION.md) distinguishes standard Lean axioms from historical certificates that rely on native computation. Nor does Lean decide whether a formal statement adequately represents the originating observation.

#### 4. Executable evidence: What did the implementation do?

The [Rust sources](rust/) and [verification records](VERIFICATION.md) describe executable checks and regressions at named states. Running those checks can establish that the tested inputs behaved as recorded, including whether a particular gate refused a move. A matching name, test result, or finite replay does not establish semantic equivalence to the Lean model. To make that claim, the implementations would need an explicit correspondence between their inputs, states, transitions, and outputs, including failure cases, proved for the claimed scope. Full Lean–Rust equivalence is not established here.

#### 5. Manuscript and continuity records: Which written claim does the proof support?

Locate the wording in the [proof manuscript](publications/SignalY.pdf) or [reading edition](publications/SignalY-Reading-Edition.pdf), then use the [evidence index](publications/READING-EDITION-EVIDENCE.md) to recover the corresponding declaration, source revision, or bounded receipt. Compare the statement and its hypotheses, not only the title or section number. A tested example, an embedded standalone proof, and a declaration included in the public aggregate build are different records. Where the index supplies only a receipt, a conditional application, or no map, the stronger claim remains gated. Publication does not fill an unmapped link.

In 406-R130, the [proof-link pages (510 to 519)](publications/SignalY.pdf#page=510) connect selected Chapter 2 and 3 claims to ten embedded Lean sources. All ten passed a standalone replay in Lean 4.36.0 at trust level zero. That receipt does not certify either chapter in full, add the supplements to the default Lake build, or establish Lean-Rust equivalence. The 59-page reading edition is unchanged.

#### 6. Independent academic review: Can another observer examine the same work and its limits?

Independent academic review is the proof context the project seeks to have observed; it is not yet established by publishing the work. A reviewer can start with one held claim and a pinned revision, read the formal statement and manuscript wording side by side, reproduce the relevant check, inspect its hypotheses and dependencies, and try a case where a witness is missing. For the recovery example, one question is whether the prose carries injectivity all the way to its conclusion. The ternary projection example shows why agreement of projected outputs is not a substitute for injectivity.

An independent report could record what the reviewer reproduced, what the formal model captures, where the claim is stronger than the evidence, and how the result relates to prior research. Record the scope and the reviewer's actual findings rather than marking the entire framework as reviewed. Public availability, an internal rerun, and a machine-checked theorem do not establish external academic review. No independent academic review is claimed here.

</details>

<details>
<summary>Technical reference: language boundaries, Tracework, and ledger status</summary>

<a name="12-layer-traversal-across-programming-languages"></a>

### 12. Flat traversal across programming languages

Consider an operation represented in Lean, Rust and C++.

The language changes. The intended relationship may remain the same.

| Medium | Representation |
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

### 13. Tracework as the traversal mechanism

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

### Ledger status

The traversal directions and ledger contracts are proposed descriptions. They are not claims that the current source implements each contract or that Lean has checked it.

The root investigation is ongoing. Establishing particular affine representations and verified traversals does not establish that every possible relationship admits such a representation.

</details>

## Conclusion

Signal Y builds bounded sets of reachable states around one recoverable relation. A move budget makes the ball inspectable. The affine lock and the retained witnesses let the ball move, grow, project, or become input to a larger construction without confusing a new view with its source. Where a required witness is missing, the traversal stays gated.

<details>
<summary>Reports</summary>

- [Buckyball fold](BUCKYBALL.md): the C60 cage, the affine lock, and the Lean checks.
- [Discrete-ball construction](BALL-GRAPH.md): membership, an expansion diagram, and standalone Lean replay.
- [Manuscript evidence index](publications/READING-EDITION-EVIDENCE.md): proof links and reading-edition references.

</details>


<details>
<summary>Detailed ledger: correspondence, repository references, and licenses</summary>

### 16. The root relationship

The larger purpose of flat traversal is to investigate how far relational simplification can go.

If the comparison is scoped within an affine carrier and its relationship is preserved across representations, the original problem need not be solved again in every representation.

The work shifts toward establishing the correspondence.

This is what makes flats useful.

The three lattices have to agree under one locked relation. A bounded flat scopes the comparison. When required evidence is missing, the proposed step remains gated.

Traversal allows the representation to change.

Nesting lets the containing flat use an inner subspace without replacing its internal relationships.

The ledger allows the movement to remain recoverable.

Tracework makes that movement executable.

The observatory makes it inspectable.

The objective is not to carry everything everywhere. It is to carry what is necessary, preserve access to what established it, and account for what changes during movement.

### Repository references

- [Formal architecture](ARCHITECTURE.md) and [maps between the three lattices](SignalY/ThreeLatticeSequence.lean)
- [Standalone verification method](SIGNAL-Y.md)
- [406-R130 proof manuscript: Nested Relations Through Quantum Geometry](publications/SignalY.pdf), 519 pages; [start with the reader path](publications/SignalY.pdf#page=2). The [59-page reading edition](publications/SignalY-Reading-Edition.pdf) is separate.
- [Chapter 2 and 3 proof map](publications/READING-EDITION-EVIDENCE.md#chapter-2-and-chapter-3-proof-link-pages) and [standalone Lean replay](publications/r130-lean/README.md)
- [Technical archive](historical-artifacts/README.md)
- [Evidence index](publications/READING-EDITION-EVIDENCE.md) and [verification record](VERIFICATION.md)
- [MIT license](LICENSE) for software and proof sources; [manuscript license](publications/README.md#license)

A claim appearing in a PDF is not necessarily admitted by the public Lean build. Rust regressions are not a proof of Lean–Rust equivalence.

</details>
