# Signal Y: Proof-first architecture for recoverable observation

Signal Y was designed from the start as a general-purpose agent harness driven by language and bounded by Lean proofs. A person or an AI can use words to state the problem, say what must stay fixed, and propose the next move. Those words direct the work: they can ask the harness to continue from the last verified step, propose a different route, or ask what evidence is missing. They are not just a description written after the math is done.

To count as verified, a proposed move has to be expressed in the mathematical model and checked against the original problem. The geometry, the witness for the specific step, and the alternatives still compatible with the observation must agree under the same locked relation. A new comparison can build on a checked result, but it has to keep the evidence that links it back. If the wording is ambiguous or the evidence is missing, the proposal stays open and the last verified result still stands.

The same way of working can be used across different problems, each with its own mathematical rules. That is what makes it general. What counts as verified is still specific to the problem. The public viewer below demonstrates the boundary with integer inputs; it does not translate arbitrary English into Lean.

## Core primitive

The framework starts from one locked affine displacement:

**B − A = r**

A and B are points in a shared affine carrier; r is their displacement. Changing the coordinate origin leaves r unchanged. An admissible movement preserves this relation (or nests a successor that retains the witness linking it to the parent) under the proved transport, recovery, and projection properties. Lean declarations define the boundary; they are not optional audits after the fact.

## Example

For `A = -1` and `B = 1`, the difference is `2`. A common shift of `-4` moves the points to `-5` and `-3`. The difference is still `2`.

The [viewer](tools/proof-view/DISCRETE-REFERENT-BALLS.md) takes `A B r shift`. Lean accepts `-1 1 2 -4` and rejects `-1 1 3 -4`. The shift is the same. The claim about the difference is not.

## Commands

Lean build (repository root):

```sh
lake build
```

Windows viewer (requires Rust and the repository's Lean toolchain):

```powershell
cargo run --manifest-path rust/Cargo.toml --locked --bin proof_view -- --referent-balls
```

## Proofs and examples

- **Start with the basic checks:** [common shift](#example), [ternary recovery](tools/proof-view/LAYER-EVIDENCE.md), then [discrete balls](BALL-GRAPH.md).
- **Cage models:** [C₆₀ and related cages](EXAMPLES.md#cage-models).
- **Root systems and unfolding:** [E₈, H₄, the 24-cell, and a Hurwitz shell](EXAMPLES.md#root-systems-and-unfolding).
- **Broadcast channels:** [from deterministic projection to public feedback](EXAMPLES.md#broadcast-channels).

The [example index](EXAMPLES.md) gives the order, the question each example answers, and its proof scope. The integer viewer checks displacement only; ternary source recovery is a separate replay. The [verification record](VERIFICATION.md) distinguishes historical builds from separately replayed proofs.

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
