# Signal Y verification checkpoint

Lean 4.36.0; combined candidate build: 392 jobs, exit 0.
Rust library regression: 126 passed, 0 failed, 1 ignored; exit 0.
Active core imports: 169; external proof modules: 22.
The standalone legacy Connected.lean bundle was excluded from the aggregate and publication; its original source is preserved locally and in the original repository.
Reconciliation: canonical signed carrier declarations, public matrix adjoint proofs, removed missing witness bundle import.
These results certify compilation and the stated tests, not all manuscript claims or Lean/Rust equivalence.
Original public baseline: birdiewildesings-web/1 commit 32f0471.

## Migration integration - 2026-12-02

- Commit: eaea41c5d5574cf89483765f9c757d830c23bb36.
- Module: [SignalY/MigrationEquivalence.lean](SignalY/MigrationEquivalence.lean).
- Command: `lake build +SignalY.MigrationEquivalence Verify`.
- Result: 394 jobs, exit 0; existing dependencies reused.
- Axioms: exactStage_preserved (propext); carrier_transport_preserved (none); compressed_transport_preserved (propext, Quot.sound).
- Independent clean baseline and Lean/Rust equivalence remain separate obligations.
