# Signal Y: Proof-first architecture for recoverable observation

Signal Y is a working harness for recoverable observation. A person or a general-purpose agent can use language to state the problem, propose the next move, and ask what evidence is missing. Signal Y guides that work without replacing the agent’s execution loop.

A move enters the verified record only when Lean checks it against the rules formalized for the problem. The move must respect the locked relation, the witness must establish that exact step, and the record must account for any alternatives left by projection. If the move opens a smaller problem, keep the evidence that links it back to the original. If the evidence is missing, leave the step open and continue from the last checked result.

## Working language

- **Pin:** Say what stays fixed while the work moves.
- **Eventuality:** Name the result you’re working toward. It’s the goal, not a promise.
- **Bound the problem:** Set the constraints, preconditions, and success conditions (CPS): what may change, what has to be true to start, and what counts as done.
- **Gate the step:** Check the evidence for this move. If it’s missing or doesn’t fit the problem, don’t advance the checkpoint.
- **Orbit:** Start where you are and follow the next supported moves toward the eventuality.
- **Audit:** If the work stops, find the first step you can’t account for and find out why.
- **Recover:** Follow the retained evidence back to the source. A source that merely fits the result is still only a candidate.
- **C:** Continue from the last checked checkpoint under the same pin. It doesn’t mean publish.

One word can be enough when the record already holds the rest. Saying **C** doesn’t restate the problem, the rules, or the last step. It tells the agent where to pick up. Language drives the work; Lean checks the claims that enter the verified record.

## Example

Pin `B − A = 2` for `A = -1` and `B = 1`. Shift both points by `-4`. The new pair is `(-5, -3)` and the difference is still `2`. That’s what **same pin** means here: a common shift moves both points without changing their signed difference.

A correct proof about another pair with difference `3` doesn’t pass this gate. It answers a different question. And if a projection makes two sources look the same, that reading alone can’t say which source produced it. The original witness still matters.

## How the work moves

**Orbit toward the eventuality. If a step won’t go through, audit why.** Keep the last checked result and name what’s missing. If that missing piece needs work of its own, make it a smaller problem with its own pin and gate. Use the same loop there. Bring the evidence back to the original gate when you have it, without changing the original goal. Sometimes the audit shows that the route can't work under the current rules. That's a result too, not a reason to mark the move as passed.

That’s the **sterile environment**: the original request, the attempts, and the verified steps stay in their own lanes. A smaller problem can help solve a larger one, but its proof only carries over when the connection is shown. The [architecture](ARCHITECTURE.md) explains what each lane needs to retain: the affine relation, the witness for the exact step, and the alternatives that still fit after projection.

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
