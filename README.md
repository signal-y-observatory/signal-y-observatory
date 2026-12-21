# Proof-first architecture for recoverable observation

This is a working harness. A person or an agent can use language to state the problem, suggest a move, or ask what evidence is missing. The harness doesn't choose the move. It checks what can go into the verified record.

Think of a climbing harness. It doesn't tell you which hold to try. If a hold won't take your weight, you can come back to your last secure point and try another route. You don't have to change where you're going, and you don't have to pretend the route works.

**Pin what stays fixed** and name the result you're working toward. Lean checks proposed moves against the rules written for that problem. A move belongs in the verified record only if it respects the pinned relation, the evidence establishes that exact step, and the record accounts for alternatives that still fit after a projection. If the evidence stops, the checked record stays where it is.

## Example

Pin `B − A = 2` for `A = -1` and `B = 1`. Shift both points by `-4`. The new pair is `(-5, -3)`, and the signed difference is still `2`. Both points moved; the relationship didn't.

A correct proof about another pair with difference `3` is still correct math. It just doesn't answer this question. And if two paths give the same reading, that reading doesn't tell you which path was taken.

## How the work moves

**Orbit toward the eventuality. If a step won’t go through, audit why.** Start from the last checked result and find the first step you can't account for. If the missing evidence needs work of its own, give that smaller problem its own pin, scope, and gate. Use the same process there. Then bring its evidence back to the **same gate** in the original problem. The goal hasn't changed, and the smaller proof only counts if it establishes what that gate asked for.

That's the recursion: a blocked step becomes a smaller problem without replacing the one you started with. Another route may still be open. An audit can also show that a route can't work under the current rules.

<details>
<summary>Follow a nested replay</summary>

The [finite ternary replay](tools/proof-view/LAYER-EVIDENCE.md) keeps two histories distinct: `202 → 40 → 13 → 1` and `202 → 40 → 1`. Both end at `1`. If the witness for `40 → 13` is withheld on the first route, that replay keeps `202 → 40` and stops there. Reaching `1` by the other route doesn't supply the missing witness.

In the workflow, the smaller problem would be to establish that exact `40 → 13` step. If its evidence fits the original gate, the first route can continue from `40`. A statement that merely gets you to `1` doesn't do that job.

The [nested-gate Lean proof](SignalY/ProofViewNestedGate.lean) checks the handoff in this model: the next step uses the exact point and carrier produced by the first, and the chain keeps its origin. The [architecture](ARCHITECTURE.md) describes what the record must retain: the affine relation, the witness for the exact step, and the alternatives that still fit after projection. These are checks of the stated model, not a claim that the viewer runs the whole workflow.

</details>

## Working language

- **Pin:** Say what stays fixed while the work moves.
- **Eventuality:** Name the result you're working toward. It's the goal, not a promise.
- **Bound the problem:** Set the constraints, preconditions, and success conditions (CPS): what may change, what has to be true to start, and what counts as done.
- **Gate the step:** Check the evidence for this move. If it's missing or doesn't fit the problem, don't advance the checkpoint.
- **Orbit:** Start where you are and follow the next supported moves toward the eventuality.
- **Audit:** If the work stops, find the first step you can't account for and find out why.
- **Recover:** Follow the retained evidence back to the source. A source that merely fits the result is still only a candidate.
- **C:** Tell the person or agent to continue from the last checked checkpoint under the same pin. It doesn't mean publish.

One word can be enough when the record already holds the rest. The original request, the attempts, and the verified steps stay in their own lanes. That’s what **sterile environment** means here: a proposal stays a proposal until the evidence fits, and a proof doesn't move from one problem to another without a shown connection.

## Proofs and examples

- **Start with the basic checks:** [common shift](#example), [ternary recovery](tools/proof-view/LAYER-EVIDENCE.md), then [discrete balls](BALL-GRAPH.md).
- **Cage models:** [C₆₀ and related cages](EXAMPLES.md#cage-models).
- **Root systems and unfolding:** [E₈, H₄, the 24-cell, and a Hurwitz shell](EXAMPLES.md#root-systems-and-unfolding).
- **Broadcast channels:** [from deterministic projection to public feedback](EXAMPLES.md#broadcast-channels).

The [example index](EXAMPLES.md) gives the order, the question each example answers, and its proof scope. The integer viewer checks displacement only; ternary source recovery is a separate replay. The [verification record](VERIFICATION.md) distinguishes historical builds from separately replayed proofs.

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

Run from the repository root (requires Rust and the repository's Lean toolchain):

```powershell
cargo run --manifest-path rust/Cargo.toml --locked --bin proof_view -- --referent-balls
```

</details>

## Left to Solve

[Left to Solve](https://lefttosolve.com/) lists math problems: some need a proof, some need a faithful Lean statement, and some are known results that still need a checked proof.

[Browse all 49,602 tracking pages](reports/left-to-solve/problems/README.md) or [open the map by affine structure](reports/left-to-solve/PROBLEMS.md). Each problem keeps its original question, checked work, and next step. The [working record](reports/left-to-solve/README.md) explains how we track that evidence.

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
