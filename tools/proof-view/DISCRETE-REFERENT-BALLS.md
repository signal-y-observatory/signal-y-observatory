# Discrete referent balls in the three-pane viewer

From the repository root in a Windows terminal, with Rust and Elan installed:

~~~powershell
elan toolchain install leanprover/lean4:v4.36.0
cargo run --manifest-path rust/Cargo.toml --locked --bin proof_view -- --referent-balls
~~~

This opens the public three-pane workbench. A ball starts with no referent, anchor, or proof result. Type the referent and press **Enter**. That records what you want to investigate; it is not a Lean verdict. **F6** opens a new ball from the viewer. **Ctrl+C** exits.

This release does not include the full-PDF pilot, the local run catalog, or private recordings.

## First check: move a locked pair

After stating the referent, enter four signed integers in this order: A, B, claimed displacement r, common shift. Press **Enter** to check the move.

- Try `-1 1 2 -4`. The pair moves from (−1, 1) to (−5, −3). Both differences are 2.
- Try `-1 1 3 -4`. Lean rejects the claimed displacement. Nothing is admitted.

The check generates a concrete Lean theorem from the four integers. It does not execute the free-text referent or automatically check an edited draft. Passing checks the affine displacement only. Exact membership and residue compatibility are separate and are not checked by this example.

**Esc** returns to the public proof viewer. Drafts, the theorem text generated for each check, and the result stay in the local ball folder. No user-created ball or run history is bundled with a release.
