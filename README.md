# Proof-first architecture for recoverable observation

A person or an agent uses language to state a problem, propose a move, or ask what evidence is missing. The harness does not choose the move. It determines what can enter the verified record.

A climbing harness does not select the next hold. If a hold will not bear weight, return to the last secure point and try another route. The destination remains fixed. An unsupported route is not recorded as supported.

**Pin what stays fixed** and name the result under construction. Lean checks each proposed move against the rules written for that problem. A move enters the verified record only when three conditions hold: it respects the pinned relation, the evidence establishes that exact step, and the record accounts for every alternative that still fits after projection. When the evidence stops, the checked record stops.

## Example

Pin $B - A = 2$ with $A = -1$ and $B = 1$. Translate both points by $-4$. The new pair is $(-5, -3)$. The signed difference remains $2$. Both points moved. The relation did not.

A correct proof about a pair whose difference is $3$ is still correct mathematics. It does not answer this question. When two paths produce the same reading, the reading alone does not identify which path was taken.

## How the work moves

**Orbit toward the eventuality. If a step will not go through, audit why.** Begin at the last checked result and locate the first unaccounted step. If the missing evidence requires its own work, give that smaller problem its own pin, scope, and gate. Apply the same process there. Return its evidence to the same gate in the original problem. The goal is unchanged. The smaller proof counts only when it establishes precisely what that gate required.

A blocked step becomes a smaller problem without replacing the original. Other routes may remain open. An audit may also show that a route is impossible under the current rules.

<details>
<summary>Follow a nested replay</summary>

The [finite ternary replay](tools/proof-view/LAYER-EVIDENCE.md) keeps two histories distinct: $202 \to 40 \to 13 \to 1$ and $202 \to 40 \to 1$. Both terminate at $1$. When the witness for $40 \to 13$ is withheld on the first route, that replay retains $202 \to 40$ and stops. Reaching $1$ by the second route does not supply the missing witness.

In the workflow the smaller problem is to establish the exact step $40 \to 13$. If its evidence satisfies the original gate, the first route continues from $40$. A statement that merely reaches $1$ does not perform that work.

The [nested-gate Lean proof](SignalY/ProofViewNestedGate.lean) checks the handoff in this model: the next step consumes the exact point and carrier produced by the preceding step, and the chain retains its origin. The [architecture](ARCHITECTURE.md) states what the record must retain: the affine relation, the witness for the exact step, and the alternatives that remain after projection. These are checks of the stated model, not a claim that the viewer executes the full workflow.

</details>

## Working language

- **Pin:** Declare what remains fixed while the work moves.
- **Eventuality:** Name the result under construction. It is the goal, not a promise.
- **Bound the problem:** Fix the constraints, preconditions, and success conditions (CPS): what may change, what must hold to begin, and what counts as done.
- **Gate the step:** Examine the evidence for this move. If it is absent or does not fit, the checkpoint does not advance.
- **Orbit:** From the current position, follow the next supported moves toward the eventuality.
- **Audit:** When progress stops, locate the first unaccounted step and determine why.
- **Recover:** Follow retained evidence back to its source. A source that merely fits the result remains a candidate.
- **C:** Instruct the person or agent to continue from the last checked checkpoint under the same pin. It does not mean publish.

One word suffices when the record already holds the remainder. The original request, the attempts, and the verified steps remain in separate lanes. That is the **sterile environment**: a proposal remains a proposal until the evidence fits, and a proof does not migrate from one problem to another without an exhibited connection.

## Proofs and examples

- **Basic checks:** [common shift](#example), [ternary recovery](tools/proof-view/LAYER-EVIDENCE.md), then [discrete balls](BALL-GRAPH.md).
- **Cage models:** [cage families by affine operation](CAGE-FAMILIES.md), from classical fullerenes to generalized, theoretical, and degree/girth cages. [Lean-checked examples](EXAMPLES.md#cage-models) are listed separately from families awaiting verification.
- **Root systems and unfolding:** [E₈, H₄, the 24-cell, and a Hurwitz shell](EXAMPLES.md#root-systems-and-unfolding).
- **Broadcast channels:** [from deterministic projection to public feedback](EXAMPLES.md#broadcast-channels).

The [example index](EXAMPLES.md) supplies order, the question each example answers, and its proof scope. The integer viewer checks displacement only; ternary source recovery is a separate replay. The [verification record](VERIFICATION.md) separates historical builds from independently replayed proofs.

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

[Browse all 49,602 tracking pages](reports/left-to-solve/problems/README.md) or [open the map by affine structure](reports/left-to-solve/PROBLEMS.md). Each problem keeps its original question, checked work, and next step. The [working record](reports/left-to-solve/README.md) explains how that evidence is tracked.

[Left to Solve proofs by shape](proofs/LEFT-TO-SOLVE.md) shows what Lean checked and what remains open. The [full proof area](proofs/README.md) also includes work outside the catalog.

**Eventuality: nothing left to solve.** A checkpoint published here is not a submission to Left to Solve.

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
