# Collatz: residue-gated affine transport

**Original problem.** Does every positive integer reach 1 under the map that halves an even integer and sends an odd integer to three times itself plus one?

**Affine shape.** Each parity branch is affine over the rationals, restricted to the corresponding integer residue class. A legal finite itinerary composes the branches, giving an exact receipt
```text
D(w) F_w(n) = A(w)n + C(w).
```
For two starts on the same itinerary, subtract to recover the transported displacement:
```text
D(w) (F_w(b) - F_w(a)) = A(w) (b-a).
```

**Witness.** The output alone is ambiguous: T(1) = T(8) = 4. Retaining the branch bit distinguishes the inputs. Itinerary legality is required; an arbitrary word does not establish a legal path.

**Checked.** Every finite orbit has a legal itinerary with the affine receipt. The source also checks the branch recovery, the orbit from 27 after 111 steps, and convergence for every power of two. It does not establish that every orbit reaches 1.

**Open.** The original universal convergence conjecture is not proved by finite-itinerary transport.

- [A Completely Readable Non-Proof of the Collatz Conjecture (PDF)](CollatzSatire.pdf): mathematical satire using these actual checked statements.
- [Lean source](CollatzAffineReceipt.lean): seven axiom reports, standard axioms or none, no unfinished proofs.

Replay with Lean 4.33.1 from this directory: `lean --trust=0 CollatzAffineReceipt.lean`. This standalone core-Lean certificate passed December 22, 2026.

[Affine proof map](../../../../proofs/README.md#iterated-and-conditional-transport)
