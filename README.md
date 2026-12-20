# Signal Y: Proof-first architecture for recoverable observation

This is a working harness that defines admissible movements via Lean proofs.  
Point any AI (or other system) at the repository and the formalized invariants act as guardrails: a step is admitted only when geometry, exact membership witnesses, and residue compatibility agree under the locked relation (or an explicitly nested successor of it). Missing evidence leaves the step gated. Everything else is outside the harness by construction.

It is a relation-locking, verification-native harness for recoverable observation—not a general-purpose agent execution loop.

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
