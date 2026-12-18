# Kinetic: what moves and what stays fixed.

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

### Live runs and nested pins (Windows)

From Windows Terminal with Rust and Elan installed, run the first command once for setup and launch. Use the second for subsequent launches.

```powershell
.\Watch-Viewer.ps1 -Setup
.\Watch-Viewer.ps1
```

The terminal prints commands and build output. The [three-pane viewer](tools/proof-view/CHAPTER8-PREVIEW.md) then opens on live and saved runs. **N** starts a check, **Enter** shows details, **U** retries an unfinished run, and **F7** toggles the run list.

Select a run, starter theorem or loaded reference. **F9**, **F10** and **F11** pin that selection over the left, middle or right pane. Each press adds a child to that pane. **Shift** plus the same key returns to its parent. **F12** hides or restores the overlays so you can change the underlying selection. **Page Up/Down** scroll the last pinned pane. Pins last for this session. They track selections and do not certify a mathematical relationship between parent and child.

## Ramanujan

[Ramanujan - The Shape of Mathematical Thought](RAMANUJAN.md)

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

[Technical notes](README-TECHNICAL.md) · [Architecture](ARCHITECTURE.md) · [License](LICENSE)
