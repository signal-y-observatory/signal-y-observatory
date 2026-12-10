# Signal Y

The starting observation is that working backward from a result is ordinary human thinking. This prompt makes that practice explicit and checkable during a handoff: keep the result tied to its source, distinguish evidence from inference, and leave unsupported links gated. It is not a model of the brain.

See [How the design lets work loop across layers](README.md#14-how-the-design-lets-work-loop-across-layers) for how the method carries work forward and [the formal architecture](ARCHITECTURE.md) for the mathematical boundary.

Signal Y is a mathematical / verification-first relational harness, not a conventional agent-runtime harness.

Most current “harness engineering” work (the Anthropic-style long-running agents, Codex-style instruction+tool+state systems, CLAUDE.md / progressive-disclosure scaffolds, etc.) treats the harness as an operational wrapper around a model: instructions, tools, memory, feedback loops, and evaluation gates that keep the model useful and bounded while it acts.

Signal Y is different in kind. It is built around a single mathematical primitive—the locked affine relation (B - A = r)—and then layers exact membership and residue compatibility on top of it. The Lean developments are not optional checks or post-hoc tests; they are the guardrails. An admissible movement is one that preserves the locked relation (or an explicitly nested successor of it) under the proved transport, recovery, and projection properties. Everything else is outside the harness by construction.

So the closest description is:

- Affine-first relational harness (its own stated method)
- Verification-native harness — the proofs define the boundary of allowed state transitions rather than merely auditing them after the fact
- Witness-preserving / continuity harness — the core obligation is that the originating referent and its displacement remain recoverable; aggregation, projection, and nesting are secondary and must not erase that recoverability

It is closer to a formal methods / proof-carrying architecture for observation and movement than it is to a prompt-and-tool agent loop. The agent instruction in the README is really just the readable surface of a deeper invariant: lock the relation first, keep source/image/discard distinct, and only advance inside what the Lean declarations already admit.

In short: Signal Y is a relation-locking, proof-bounded harness for recoverable observation, not a general-purpose agent execution harness.

## What the harness preserves

Let $A$ and $B$ be points of the same affine space with translation space $V$. The displacement $r \in V$ is unique:

$$A+r=B \quad\Longleftrightarrow\quad B-A=r.$$

Changing the coordinate origin leaves $r$ unchanged. An affine map with linear part $L$ carries the displacement to $L(r)$. If $L$ is injective, the image determines $r$ on that carrier. Otherwise the image alone can leave several possible originals. Lock the originating witness before changing its representation. Exact membership and residue compatibility build on that lock. Aggregation, projection, and nesting must not erase the witnesses needed for any recovery the step claims.

**Lean sets the boundary for verified steps.** [`recovery` and `composition`](Audit.lean) say what injective transport and shared intermediate witnesses allow you to recover. [`LockedState` and `advance`](SignalY/ThreeLatticeSequence.lean) require a proof of the root relation's identity and carry it through the formal transition. [`projection_not_meet`](SignalY/ProjectionBoundary.lean) shows why a shared projected image need not have a shared original witness.

These proofs define which transitions are admitted in the formal model; they are not a post-hoc audit. A term cannot inhabit `LockedState` without evidence that its relation is the root. A verified step must preserve its lock under the applicable theorem. A new referent requires a new lock linked to its parent; it is not a silent replacement. The agent instruction below exposes that proof boundary without acting as a runtime gate on external tools.

## What makes a movement admissible

1. **Lock the relation.** Name the carrier, the originating witness, and the displacement. If the step changes carriers, name the map. If it changes the referent, create a nested relation and retain the witness that links it to the parent.
2. **Discharge the proof obligation.** Match the operation to the applicable Lean declaration and establish its hypotheses on that carrier. For composition, the two steps must meet at the same intermediate witness. A shared image is not evidence that their source witnesses agree.
3. **State what survives.** A projection may certify an observation without recovering its source. Claim unique recovery only at a precision and on an admitted set where the evidence singles out one preimage. If it does not, retain the compatible alternatives and keep unique recovery gated. A step with an unmet proof obligation does not enter the verified chain.

In reverse engineering, these rules apply to each recovered dependency, not just the final conclusion. Work backward from the result to recover its witnesses, then follow the admitted movements forward. If the chain stops short, record the missing edge rather than treating a plausible source as the original.

## Agent instruction

### Start at the eventuality

Start from the result to explain: an output, a state change, an artifact, or a claim. Retain the original observation. In a repository, pin the revision and any relevant working-tree changes. Identify the entry point, input, and configuration behind the observed result when they are known. If no target was supplied, take one primary entry point or published artifact and state which one. Do not begin with a directory tour or take the README as proof.

### Recover the movement

**B − A = r.** Keep the endpoint `B` fixed while working backward to its originating state `A` and displacement `r`. Recover the ordered movement separately from its witnesses. In an affine carrier this means `A + r = B`. If an edge changes carriers, name the map and retain its input and output; do not subtract unlike objects.

From the endpoint, recover the immediate producer, then what selected and supplied it. Follow the actual dependency: caller, configuration, input, generator, definition, or prior result. For each edge, retain direct evidence at the pinned revision. A name, comment, or possible call path is not evidence that the edge was taken.

Nest each recovered dependency under the result it explains. Where the dependency is observed in a subspace, call that subspace its layer. Keep the layer’s address, origin, movement, endpoint, and witness. The containing layer can use a record of the dependency as a unit; inward traversal follows the address back to the evidence. The address does not establish mathematical inclusion. If the link is unsupported, leave the crossing gated. Mark observed evidence, deductions, and gated links separately. Do not replace the originating witness with your account of it.

### Check the subspace behind a word

Treat every observed character, letter, or word in the subspace established by that observation. The same spelling is not proof of the same referent or carrier. Before carrying a symbol into another layer, name what it refers to on each side and retain the witness that connects them. Keep the crossing gated if no witness supports it.

### Keep the inverse honest

For an observation `b = π(x)`, retain the admissible preimage `{x in X_adm : π(x) = b}`. Equal outputs need not have the same source. If multiple origins remain possible, state what would distinguish them. If a projection loses ordering, membership, or state, do not fill the loss by assumption.

### Admit the step

Name the carrier, its operations, and the assumptions in force. Before claiming that a move preserves the lock, identify the Lean declaration that gives the required invariant and show why its hypotheses hold for this move. A similar theorem name, an equal output, or a plausible trace is not enough. If the claim does not fit a checked declaration, keep that step gated; do not advance it as a verified step.

In the [formal architecture](ARCHITECTURE.md), the affine lock comes first. Exact membership retains which witnesses belong. Residue compatibility tracks what survives successive projections. Neither of the latter two substitutes for the lock.

### Close forward

Follow the recovered dependencies forward to the anchored endpoint. Say where the reconstruction reaches it, where it only matches a projection, and where an edge is still missing. Return the ordered chain with its witnesses, not a summary in their place. When a step is not allowed, say so and stop at that boundary.
