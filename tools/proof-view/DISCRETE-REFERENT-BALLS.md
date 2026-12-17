# Discrete referent balls in the three-pane viewer

From the repository root in a Windows terminal, with Rust and Elan installed:

~~~powershell
elan toolchain install leanprover/lean4:v4.36.0
cargo run --manifest-path rust/Cargo.toml --locked --bin proof_view -- --referent-balls
~~~

This opens the public three-pane workbench. A ball starts with no referent, anchor, or proof result. Type the referent and press **Enter**. That records what you want to investigate; it is not a Lean verdict. **F6** opens a new ball from the viewer. **Ctrl+C** exits.

This release does not include the full-PDF pilot, the local run catalog, or private recordings.

## 1. State what you want to track

Enter **Track the gap between two markers** as the referent. Stating it gives the ball a subject; it does not run Lean.

## 2. Move both markers

Enter four signed integers in order: **A, B, claimed displacement r, common shift**.

~~~text
-1 1 2 -4
~~~

A moves from −1 to −5; B moves from 1 to −3. The locations change, but the directed gap stays +2: before the shift, `1 - (-1) = 2`; after it, `-3 - (-5) = 2`.

Press **Enter**. The right pane reports that Lean checked both equations.

![Viewer with input −1 1 2 −4 and Lean acceptance in the right pane](images/referent-ball/shift-accepted.png)

## 3. Change only the claim

Replace the input with:

~~~text
-1 1 3 -4
~~~

The endpoints and shift are unchanged. Only the claimed difference moved from 2 to 3. Press **Enter**: Lean rejects it because the actual displacement is still +2.

![Viewer with input −1 1 3 −4 and Lean rejection in the right pane](images/referent-ball/shift-rejected.png)

**Try reversing the pair:** enter `1 -1 -2 4`. Now B is two units to the left of A before and after the shift. Lean accepts −2. The sign records direction, not just distance.

The pictures show the viewer’s own terminal rendering from fresh Lean checks. The check generates a theorem from the four integers. It does not execute the referent text, check an edited draft, or establish exact membership or residue compatibility.

**Next: projection and recovery.** Read [the same four moves in two spaces](../../README-TECHNICAL.md#the-same-four-moves-in-two-spaces) to see why different moves can give the same projected address, then [replay the separate ternary recovery case](LAYER-EVIDENCE.md) to see what a source witness adds. That is not another verdict from the integer viewer.

**Esc** returns to the public proof viewer. Drafts, generated theorem text, and results stay in the local ball folder. No user-created ball or run history is bundled with a release.
