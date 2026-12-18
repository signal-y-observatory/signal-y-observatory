# Signal Y Windows viewer preview

The preview opens the original three panes: **Starter Proofs**, **Referent Pins**, and **Lean Checks**. The right pane holds the live queue and saved runs. Opening it does not start a proof run.

## Set up and open

Use Windows Terminal with synchronized output support and a recent Rust toolchain. Install Elan so `lake` uses the repository's pinned Lean toolchain. From the root of a local checkout, run:

```powershell
powershell -NoProfile -File tools/proof-view/Install-Chapter8-Dependencies.ps1
lake build +SignalY.ThreeLatticeSequence +SignalY.ProjectionBoundary +SignalY.Tetracode
cargo run --locked --manifest-path rust/Cargo.toml --bin proof_view -- --chapter8
```

The first command downloads the pinned Mathlib dependencies for the 19 Chapter 8 panels. It is slower on a new checkout. This is a local terminal application, not a viewer that runs on the GitHub page.

## Use the Runs pane

- **N** starts a run. **U** on an unfinished Chapter 8 recording starts a fresh check from the beginning and preserves the old recording. Pressing **U** again while that retry is running or queued selects the existing retry in the same viewer.
- **Enter** opens the selected run's definitions in the right pane. In details, use **Left/Right** to review saved frames, **1–3** to set a bookmark, and **Tab** to cycle bookmarks. In the list, **C** marks a run and compares it with the next run you mark.
- **F7** switches between the Runs pane and the normal Lean report. The other two panes stay visible.
- `=` marks a stage with at least one recorded verified frame, `>` marks a check awaiting its first recorded frame, and `.` means no frame has been verified. The ASCII examples hold still while waiting rather than animating on a timer. A saved recording is history, not a fresh Lean check.

The Chapter 8 examples are finite demonstrations or mathematical models checked under the stated hypotheses. They are not measurements or a proof of physical equivalence.

## Verify locally

```powershell
cargo test --locked --manifest-path rust/Cargo.toml --bin proof_view --bin proof_view_chapter8
cargo run --locked --manifest-path rust/Cargo.toml --bin proof_view -- --chapter8-catalog-smoke
cargo run --locked --manifest-path rust/Cargo.toml --bin proof_view_chapter8 -- --verify
```

The catalog test exercises the three-pane view, a real checked frame, the ASCII trace, repeated retry handling, and archived comparison. The final command checks all 19 Lean panels and the custom field-pair case. A warm replay verifies the viewer and proof route but does not by itself verify an empty-cache installation.
