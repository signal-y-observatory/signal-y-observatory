# Statement sources for the affine audit

This is a source join, not a new catalog or a proof run. The working queue is still the same 49,602 entries with the same proof-status labels. A published Left to Solve export was matched using its exact entry references so that a source cannot silently move from one question to another. The map still displays the questions, not those join keys.

## Coverage

- The [public export](https://huggingface.co/datasets/Left-To-Solve/open-problems) matches **49,573** queue entries. **29** are absent from that release and need a newer or individual source.
- It supplies Lean propositions for **36,695** entries, **34,853** of them newly located in this audit. The older checked-in queue remains the authority for status. A proposition from the export is not assumed to be the latest revision or to match the original.
- **12,799** entries have an informal statement in the export but no Lean proposition located there; **79** have only a source link. Use the originals in these lanes, not a guess based on a title.
- [Five new statement comparisons](SHAPE-NOTES.md) separate midpoint geometry from metric obligations, and projection fibers from sections of a fixed carrier. A typed clue does not count as a reviewed shape.

[Line, span, and projection comparisons](LINE-SPAN-BATCH.md) add twelve reviewed entries representing eleven original questions. A pending result or preprint claim is not a verified solution. The [metric-boundary batch](METRIC-BATCH.md) adds twenty original questions, bringing reviewed placements to 55. The [cover, partition, and gluing batch](COVER-PARTITION-GLUING.md) adds three original comparisons, for 58 reviewed placements. The [incidence symmetry and labeled-array batch](INCIDENCE-SYMMETRY-BATCH.md) adds six original comparisons, bringing reviewed placements to 64. The [lattice polytope batch](LATTICE-POLYTOPE-BATCH.md) adds three original comparisons, bringing reviewed placements to 67.

## Files

- [Statement-source map (compressed CSV)](statement-bound-audit.csv.gz) includes the original link or pinned Lean link, proof lane, shape-review status, and existing docs.
- [Coverage and checksums](source-coverage.json) gives the source revision, outgoing file digest, and reviewed/unreviewed counts.
- [Join script](join_bulk_statements.py) accepts four paths in order: the frozen queue CSV, prior affine-pass CSV gzip, original Parquet file, and output directory. It reads Parquet using DuckDB. The original [Parquet release](https://huggingface.co/datasets/Left-To-Solve/open-problems/resolve/6a910b8454eea6d437f493e00e257c187a700517/data/open-problems.parquet) is pinned in the coverage file and not duplicated here. No original question texts or contributed proof files are republished here.

Reconcile the next batch against the statement and its original source before moving its shape from a clue to a reviewed placement. Where the source gives a narrower Lean result, keep the missing part visible.

No new proofs, no external submission.
