# Windows terminal viewer

The viewer checks a common integer shift with Lean. The GitHub page shows the commands and recorded results; it is not a browser app.

## Commands

From the repository root, with Rust and Elan installed:

~~~powershell
elan toolchain install leanprover/lean4:v4.36.0
cargo run --manifest-path rust/Cargo.toml --locked --bin proof_view -- --referent-balls
~~~

## Input and result

The first input is a description of the referent. It is saved as text and is not executed. The second input is four signed integers: `A B r shift`. Lean checks whether `B - A = r` holds before and after adding the shift to both points.

| Input | Before | After | Lean result |
| --- | --- | --- | --- |
| `-1 1 2 -4` | `(-1, 1)` | `(-5, -3)` | Accepted: the difference is `+2`. |
| `-1 1 3 -4` | `(-1, 1)` | `(-5, -3)` | Rejected: the difference is `+2`, not `+3`. |
| `1 -1 -2 4` | `(1, -1)` | `(5, 3)` | Accepted: the difference is `-2`. |

Terminal screenshots: [accepted claim](images/referent-ball/shift-accepted.png) and [rejected claim](images/referent-ball/shift-rejected.png).

## Keys

| Key | Action |
| --- | --- |
| Enter | Saves the referent or checks the submitted integers. |
| F6 | Opens a new ball from the viewer. |
| Esc | Returns to the proof viewer. |
| Ctrl+C | Exits. |

## Scope

This check does not establish exact membership, residue compatibility, or which path produced a result. The [ternary recovery case](LAYER-EVIDENCE.md) is separate. The public release does not include the local run catalog, private recordings, or full-PDF replay.
