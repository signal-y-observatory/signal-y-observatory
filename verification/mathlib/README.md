# Optional Mathlib determinant verification

From the repository root run `lake build SignalY`. Then enter `verification/mathlib`, run `lake update` only if dependencies are missing (retain the committed manifest), and `lake exe cache get`. Set LEAN_PATH to the absolute path of the root `.lake/build/lib/lean` and run `lake env lean NiemeierStructuralDet.lean`.

Lean 4.36.0 and Mathlib revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 are pinned. The canonical checkout test exited 0 in 27.14 seconds using cached dependencies. The original_gram_det theorem proves determinant one for the original gram24 matrix over rationals. Its axiom report includes standard Lean axioms and seven native_decide certificates, but no sorryAx. This does not prove general Bareiss correctness or the complete three-lattice dependency. A fresh dependency installation has not yet been tested.

For the integrated carrier check, include this directory in LEAN_PATH alongside the root build directory. Run `lake env lean -o NiemeierMatrixSynthesis.olean NiemeierMatrixSynthesis.lean`, then `lake env lean -o NiemeierStructuralDet.olean NiemeierStructuralDet.lean`, then `lake env lean NiemeierIntegratedCarrier.lean`. Generated olean files are local build artifacts.
