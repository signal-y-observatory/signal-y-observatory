# Signal Y: Strict Math Harness

This is a working harness for checking claims in real life and online. This repository contains the Lean proofs, a Rust viewer, and examples you can run.

## Example

Start with `A = -1` and `B = 1`. The difference is `2`. Shift both by `-4` and the points become `-5` and `-3`. The difference is still `2`.

The [viewer](tools/proof-view/DISCRETE-REFERENT-BALLS.md) takes `A B r shift`. Lean accepts `-1 1 2 -4` and rejects `-1 1 3 -4`. The shift is the same. The claim about the difference is not.

## Run it

Build the Lean project from the repository root:

```sh
lake build
```

Run the viewer on Windows with Rust and the repository's Lean toolchain installed:

```powershell
cargo run --manifest-path rust/Cargo.toml --locked --bin proof_view -- --referent-balls
```

## Read the math

- [Affine displacement in the ternary model](SignalY/AffineTranslationMovement.lean): `movementPair_displacement`.
- [Ternary recovery example](tools/proof-view/LAYER-EVIDENCE.md): the same projected value can come from different sources.
- [Discrete balls](BALL-GRAPH.md): what you can reach from an anchor in a given number of moves.
- [Buckyball example](BUCKYBALL.md).

The integer viewer checks displacement only. It does not prove which path was taken. See the [verification record](VERIFICATION.md) for what Lean proves and what is checked separately.

<a name="signal-y-discrete-balls-and-recoverable-traversal"></a>
<a name="start-here-one-relation-five-stops"></a>
<a name="core-observational-unit"></a>
<a name="build-a-ball-around-a-locked-relation"></a>
<a name="one-ball-two-movement-rules"></a>
<a name="the-same-four-moves-in-two-spaces"></a>
<a name="how-the-construction-keeps-going"></a>
<a name="what-stays-stable-and-what-transforms"></a>
<a name="14-how-the-design-lets-work-loop-across-flats"></a>

[Technical notes](README-TECHNICAL.md) · [Architecture](ARCHITECTURE.md) · [License](LICENSE)
