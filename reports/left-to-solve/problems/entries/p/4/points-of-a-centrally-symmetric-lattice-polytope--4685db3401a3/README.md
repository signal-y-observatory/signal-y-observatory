# Points of a centrally symmetric lattice polytope

## Original question

If a centrally symmetric lattice polytope contains the origin as its only interior lattice point, must some integer unimodular affine change of coordinates put it inside the cube with all coordinates between −1 and 1?

- [Original MathOverflow question](https://mathoverflow.net/questions/445559)
- [Catalog entry](https://lefttosolve.com/p/mo-445559)
- [Pinned Lean statement](https://github.com/lefttosolve2/open-math-agents/blob/3211839da681b6e2eb741bb15065194e640d95f4/statements/mo-445559.lean)
- [Pinned Lean proof](https://github.com/lefttosolve2/open-math-agents/blob/3211839da681b6e2eb741bb15065194e640d95f4/proofs/mo-445559.lean), credit @marcusbuffett

## Affine shape

Reviewed against the original. The carrier is a centrally symmetric integer hull with exactly one interior lattice site; the move is an integer unimodular affine map. Symmetry, original lattice membership and the interior condition must travel with the carrier. The target is simultaneous containment in a fixed cube, not containment after an arbitrary real linear change.

## Verified answer

**No.** The catalog supplies a four-dimensional counterexample, sufficient to disprove the unrestricted question. Its original pinned statement blob is f238a9f48268e12e7fe073854d2ee6b4804c1eda and its proof blob is dde9e9c3207e3df3154e60349db7ebeca5040e12. The proof body was independently replayed in Lean 4.33.1 at trust level zero. Only imports and the declaration of the identical original proposition were changed; the theorem body was byte-identical. OMA.solution depends on propext, Classical.choice and Quot.sound, not an unfinished statement. The lint warnings belong to the original proof; compilation succeeded. Replay SHA-256 3b867f7428c42a30e0099f7d68f2aa2da7548d4ed604a2ad03c95c7e2a25952c.

The proof uses 32 symmetric integer generators, proves that the hull has only the origin as an interior lattice point, and shows that any integer affine map placing the hull in the cube must have every matrix row zero, contradicting unimodularity. Symmetry cancels the possible translation by testing both x and −x; the surviving affine readings are exactly the row functionals on the original lattice. This answers the original existence question rather than only displaying candidate coordinates.

## Exact correspondence with the existing 24-cell

[Cell24LatticeChart.lean](Cell24LatticeChart.lean) checks the actual catalog generator coordinates against the existing [Cell24ChainRecovery.lean](../../../../../../../verification/mathlib/Cell24ChainRecovery.lean) root shell. Its chart is

    T(z) = (2z₀+z₃, 2z₁+z₃, 2z₂+z₃, z₃).

The chart retains differences, and its image is exactly the integer sublattice whose four coordinates have common parity. On that sublattice the inverse is recovered by subtracting the last coordinate and dividing the first three differences by two. It is not a unimodular map onto the ambient integer lattice.

The 32 transformed generators are exactly the 24 existing doubled D₄ root sites (two nonzero coordinates, each ±2) and eight auxiliary midpoint sites. Each auxiliary site has an explicit pair of original shell sites as a midpoint witness. The real linear image of the catalog hull equals the convex hull of the actual existing shell. The lattice has not been silently replaced by all of ℤ⁴. The original fold/chain recovery proofs remain distinct from this lattice-containment obstruction.

The transformed hull contains exactly 49 points in the common-parity lattice: 24 roots, the origin, eight doubled coordinate-axis sites and sixteen sign vectors with entries ±1. A checked finite table gives original shell midpoint witnesses for all 25 non-root readings; the hull inequalities restrict every parity-compatible lattice point to the exact finite candidate set. The 32 generating coordinates are not the full lattice-point inventory.

## Status

Closed at the original yes/no scope: a verified four-dimensional counterexample, with a separately checked correspondence to the existing 24-cell lattice. This is neither a new priority claim nor an external submission.
