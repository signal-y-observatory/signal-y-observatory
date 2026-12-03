# Optional Mathlib determinant verification

From the repository root run `lake build SignalY`. Then enter `verification/mathlib`, run `lake update` only if dependencies are missing (retain the committed manifest), and `lake exe cache get`. Set LEAN_PATH to the absolute path of the root `.lake/build/lib/lean` and run `lake env lean NiemeierStructuralDet.lean`.

Lean 4.36.0 and Mathlib revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 are pinned. The canonical checkout test exited 0 in 27.14 seconds using cached dependencies. The original_gram_det theorem proves determinant one for the original gram24 matrix over rationals. Its axiom report includes standard Lean axioms and seven native_decide certificates, but no sorryAx. This does not prove general Bareiss correctness or the complete three-lattice dependency. A fresh dependency installation has not yet been tested.

For the integrated carrier check, include this directory in LEAN_PATH alongside the root build directory. Run `lake env lean -o NiemeierMatrixSynthesis.olean NiemeierMatrixSynthesis.lean`, then `lake env lean -o NiemeierStructuralDet.olean NiemeierStructuralDet.lean`, then `lake env lean NiemeierIntegratedCarrier.lean`. Generated olean files are local build artifacts.

## Setspace analytical verification

After building SignalY and installing the pinned Mathlib dependencies as above, run `./build-setspace.ps1` from this directory in PowerShell with lake on PATH. The script registers all 72 analytical modules in dependency order, uses two Lean threads, and stops on failure. Use `-CheckOnly` to list the registered order. All 69 original sources compiled sequentially with exit zero; 176 printed theorem axiom receipts used only standard Lean axioms. SHA-256 comparison matched all 69 local originals. The script registration was checked; a fresh dependency installation and full script rerun remain untested.

CP-SY-AUD-004.78: SetspaceMasterComplete adds five checked theorems for multiplicity and character absolute summability, joint HasSum, joint summability and complete master identity. Standalone check exit 0 in 36.00 seconds; all five axiom receipts contain only propext, Classical.choice and Quot.sound. The full 70-module script has not been rerun.

CP-SY-AUD-004.80: SetspaceResidueBinding and SetspaceResidueComplete add 20 theorems for bounded divisor/depth recovery, nested cylinder compatibility, displacement and observation preservation, admissible resolution existence, term and master recovery, schedule independence, and the analytical master identity under admissible schedules. Combined three-module verification (including SetspaceMasterComplete) exited 0 in 77.61 seconds; 25 standard-axiom receipts, no sorryAx or native certificates. This establishes sufficient-resolution representation compatibility, not indispensability of residues or recovery from arbitrary coarse residues. The full 72-module script has not been rerun.
