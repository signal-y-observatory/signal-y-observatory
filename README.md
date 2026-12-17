# Signal Y: Strict Math Harness

This is a working harness for checking claims in real life and online. The repository contains Lean proofs, a Rust viewer (jank), and examples.

[Manuscript (PDF)](publications/SignalY.pdf) | [Direct download](https://raw.githubusercontent.com/signal-y-observatory/signal-y-observatory/main/publications/SignalY.pdf)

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

## Ramanujan

[Ramanujan - The Shape of Mathematical Thought](RAMANUJAN.md)

## Proofs and examples

- [Affine displacement in the ternary model](SignalY/AffineTranslationMovement.lean): `movementPair_displacement`.
- [Ternary recovery example](tools/proof-view/LAYER-EVIDENCE.md): the same projected value can come from different sources.
- [Discrete balls](BALL-GRAPH.md): what you can reach from an anchor in a given number of moves.
- [Buckyball](BUCKYBALL.md), [C20](C20-FOLD.md), [gaudiene](GAUDIENE-PROJECTION.md), [cubene](CUBENE-FOLD.md), and [1,7-quadricyclene](QUADRICYCLENE-FOLD.md).
- [E8 reflection fold](E8-FOLD.md).
- [24-cell unfolding overlap](24-CELL-OVERLAP.md), [E8 to H4 projection](H4-FOLD.md), and [radial inversion](RADIAL-INVERSION.md).
- [Broadcast capacity by affine projection](BROADCAST-PROJECTION.md): an exact deterministic case, compared with the general uncomputability result.
- [Broadcast capacity with erasure noise](BROADCAST-ERASURE-PROJECTION.md): the same possible readings can have different capacities.
- [Shared versus independent erasures](BROADCAST-ERASURE-COUPLING.md): separate decoding and pooled decoding preserve different information.
- [Broadcast erasures with feedback](BROADCAST-ERASURE-FEEDBACK.md): public acknowledgments separate the two sum capacities.
- [Broadcast feedback across symmetric erasures](BROADCAST-FEEDBACK-FAMILY.md): fixed individual success rates, different joint misses.

The integer viewer checks displacement only. It does not prove which path was taken. The [verification record](VERIFICATION.md) lists the Lean proofs and the separate checks.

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
