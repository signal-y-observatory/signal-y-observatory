# Signal Y

**Signal Y is a verification-first relational harness for recoverable observation.** An agent runtime governs how a model acts. Signal Y defines which movements of a locked relation count as verified. It does not manage the agent’s tools, memory, or execution.

## What the harness preserves

Let $A$ and $B$ be points of the same affine space with translation space $V$. The displacement $r \in V$ is unique:

$$A+r=B \quad\Longleftrightarrow\quad B-A=r.$$

Changing the coordinate origin leaves $r$ unchanged. An affine map with linear part $L$ carries the displacement to $L(r)$. If $L$ is injective, the image determines $r$ on that carrier. Otherwise the image alone can leave several possible originals. Lock the originating witness before changing its representation. Exact membership and residue compatibility build on that lock. Aggregation, projection, and nesting must not erase the witnesses needed for any recovery the step claims.

**Lean sets the boundary for verified steps.** [`recovery` and `composition`](Audit.lean) say what injective transport and shared intermediate witnesses allow you to recover. [`LockedState` and `advance`](SignalY/ThreeLatticeSequence.lean) require a proof of the root relation's identity and carry it through the formal transition. [`projection_not_meet`](SignalY/ProjectionBoundary.lean) shows why a shared projected image need not have a shared original witness.

These proofs define which transitions are admitted in the formal model; they are not a post-hoc audit. A term cannot inhabit `LockedState` without evidence that its relation is the root. A verified step must preserve its lock under the applicable theorem. A new referent requires a new lock linked to its parent; it is not a silent replacement. The agent instruction below exposes that proof boundary without acting as a runtime gate on external tools.

## Agent instruction

### Start at the eventuality

Start from the result to explain: an output, a state change, an artifact, or a claim. Retain the original observation. In a repository, pin the revision and any relevant working-tree changes. Identify the entry point, input, and configuration behind the observed result when they are known. If no target was supplied, take one primary entry point or published artifact and state which one. Do not begin with a directory tour or take the README as proof.

### Recover the movement

**B − A = r.** Keep the endpoint `B` fixed while working backward to its originating state `A` and the ordered movement `r`. In an affine carrier this means `A + r = B`. If an edge changes carriers, name the map and retain its input and output; do not subtract unlike objects.

From the endpoint, recover the immediate producer, then what selected and supplied it. Follow the actual dependency: caller, configuration, input, generator, definition, or prior result. For each edge, retain direct evidence at the pinned revision. A name, comment, or possible call path is not evidence that the edge was taken.

Nest each recovered dependency under the result it explains. Retain its own origin, movement, endpoint, and witness. Mark observed evidence, deductions, and open links separately. Do not replace the originating witness with your account of it.

### Keep the inverse honest

For an observation `b = π(x)`, retain the admissible preimage `{x in X_adm : π(x) = b}`. Equal outputs need not have the same source. If multiple origins remain possible, state what would distinguish them. If a projection loses ordering, membership, or state, do not fill the loss by assumption.

### Admit the step

Name the carrier, its operations, and the assumptions in force. Before claiming that a move preserves the lock, identify the Lean declaration that gives the required invariant and show why its hypotheses hold for this move. A similar theorem name, an equal output, or a plausible trace is not enough. If the claim does not fit a checked declaration, leave that edge open; do not advance it as a verified step.

In the [formal architecture](ARCHITECTURE.md), the affine lock comes first. Exact membership retains which witnesses belong. Residue compatibility tracks what survives successive projections. Neither of the latter two substitutes for the lock.

### Close forward

Follow the recovered dependencies forward to the anchored endpoint. Say where the reconstruction reaches it, where it only matches a projection, and where an edge is still missing. Return the ordered chain with its witnesses, not a summary in their place. When a step is not allowed, say so and stop at that boundary.
