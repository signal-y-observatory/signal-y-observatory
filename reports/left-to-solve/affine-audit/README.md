# Initial affine-shape audit

**Eventuality:** Organize all 49,602 remaining catalog entries from the frozen intake before attempting to solve the catalog. Work from the original mathematical questions, not IDs or titles. Organize the docs and already existing Lean files as evidence; a GitHub push is a checkpoint, not completion.

## What counts as an audited shape

Record the carrier, the permitted move, what survives that move, and the exact requested result. Note any information lost by projection or comparison. Put a bounded case under its parent question. Keep different conclusions separate even when they share a construction. If a problem needs extra structure, name it: for example, arbitrary affine maps preserve collinearity but do not preserve circles.

A reviewed placement has a statement-level note. A typed clue only records an explicit construction in a located Lean proposition; it is not proof of invariance. A row with no supported affine placement stays open until audited. Do not count a missing statement as “not affine,” or count a declaration sighting as a finished map.

## Working record

- [Problem-first view](../PROBLEMS.md)
- [Statement-level shape notes](SHAPE-NOTES.md)
- [Finite-incidence map and existing Lean proof](../finite-incidence/README.md)
- [Finite affine configurations and existing Lean proof](../finite-affine-configurations/README.md)
- [Frozen inventory and proof-status lanes](../intake-2026-12-20/README.md)
- [All rows, ordered by audit state and shape (compressed CSV)](first-pass.csv.gz)
- [Exact input, counts, and statement examples](coverage.json)

## Contributed statement sources

The [bulk statement join](bulk-statements/README.md) now supplies thousands of additional original texts and Lean propositions. It preserves the frozen review lanes. The following note records the gap at the first pinned-checkout pass.

## First-pass source gap

The pinned Formal Conjectures checkout is only one source of statements. Obtain the catalog's contributed formal statements or source originals for the rows not found there. For the located statements without an explicit affine clue, inspect definitions and hypotheses; do not make placement from a topic label or force an affine reading.

No new Lean proofs were made in this pass. No proof was submitted to Left to Solve.
