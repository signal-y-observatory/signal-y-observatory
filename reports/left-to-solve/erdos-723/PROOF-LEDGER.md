# Technical record: Erdős 723

This preserves the working derivations, archive checks, and test fixtures. For the current goal, open gates, and next step, see the [problem map](README.md). Earlier status statements below describe their checkpoints, not the current state.

## Held statement

[Left to Solve's exact target](https://lefttosolve.com/p/Erdos723.erdos_723.variants.leq_11) is that the order of every finite projective plane of order at most 11 is a prime power. This is the bounded known result, not the general prime-power conjecture. The site's reductions already handle order 6. Its [remaining order-10 obligation](https://lefttosolve.com/p/Erdos723.erdos_723.variants.leq_11.R2.H3) asks for a Lean proof that no such plane exists.

## Checked

[Order10RowCombinations.lean](Order10RowCombinations.lean) takes the line-size and unique-intersection conditions on a Boolean incidence table indexed by 111 lines and 111 points. It checks:

1. A row has 11 ones. Two distinct rows have exactly one common one.
2. Over the binary field, every pair of rows has dot product 1.
3. For two binary combinations of the rows, the dot product is the product of their coefficient sums in the binary field.
4. A combination with even coefficient parity is orthogonal to every row combination.
5. The number of nonzero entries of a combination on each line has the same parity as its coefficient sum.
6. An odd combination meets every line.
7. An odd combination has at least 11 support points: it meets all 111 lines, and each point is on 11 lines.
8. Selecting every line gives the all-ones word.
9. Row combinations add coefficient by coefficient. Flipping the selected lines flips every bit of the word.
10. A word and its complement have support sizes that sum to 111. The complement of an even combination is odd, so an even combination has at most 100 nonzero entries.

These are consequences of the incidence hypotheses, not a proof that the incidence table can or cannot exist. Parity does not determine the exact number of nonzero coordinates. In particular, it does not exclude a codeword of weight 19.

## Toward the primitive weight-19 case

Lean checks that an odd combination meeting a line in at most five points meets it in one, three, or five. It also checks that the three incidence totals force 68 one-point lines, 37 three-point lines, and 6 five-point lines. This recovers the row classes in [Figure 1 of the SAT proof](https://arxiv.org/html/2012.04715v1#S2.SS3) from the stated counts.

Lean now checks the two incidence totals from the geometry for any 19-point support. Each of the 19 points is on 11 lines, for 209 point-line incidences. Each ordered pair of distinct points is on exactly one line, for 342 ordered pair incidences, or 171 after dividing by two. The theorem weight19RowCountsFromIncidence groups the sums by the one-, three-, and five-point lines and derives all three row counts directly. A line meeting the support in k points contributes k point-line incidences and k(k-1) ordered pair incidences. The intersection-size restriction remains a hypothesis. This file does not yet show that the primitive case must occur or establish its five-point ceiling.

## The five-point ceiling

Lean checks that adding a line word changes the weight from 19 to 30 minus twice the intersection size. An odd word can meet a line in 1, 3, 5, 7, 9, or 11 points. The last three would give a word of weight 16, 12, or 8, respectively. The theorem weight19LineCeilingFromExclusions proves the ceiling if those three outcomes are excluded for the line being added.

The [published classification](https://arxiv.org/html/2012.04715v1#S2.SS2) distinguishes oval, 16-type, and primitive weight-19 words. Lean now rules out weight 8. Pick one support point of a nonzero even row combination. Each of the eleven lines through it must contain another support point because its intersection with the word is even. The second points are distinct because two points determine a unique line. Including the starting point gives at least twelve. Adding a line to an odd combination gives an even one, so the eleven-point intersection of a weight-19 word is impossible. The next section records a stronger argument for the primitive case.

## The accepted profile and the open contradiction

Left to Solve already accepted the [primitive weight-19 profile](https://lefttosolve.com/p/Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R2.H1), proved by [denstu473 in PR #174042](https://github.com/lefttosolve2/open-math-agents/pull/174042). It gives the one-, three-, and five-point intersections, their counts, a per-point identity, and orthogonality to every vector orthogonal to the incidence rows. It is a checked step on the Boolean-incidence route, not a solution of order 10.

The catalog word adjoins the coefficient sum ahead of the 111 point entries. The lemmas catalogWordTail and catalogWeightEqSupport check that the point entries and their weight are the same as in this file. The accepted proof excludes a seven-point or larger intersection because the line and the word obtained by adding it would both be lighter than 19. Their sum is the original extended word, contradicting primitivity. Separate weight-12 and weight-16 exclusions are not needed to establish this profile. The weight-16 branch of the full plane proof remains separate.

A standalone Lean 4.33.1 trust-zero replay combined the exact [merged proof source](https://github.com/lefttosolve2/open-math-agents/blob/517feb5d1c63764826a500ef6a01ad7b8ea88652/proofs/Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R2.H1.lean) with the [merged reduction](https://github.com/lefttosolve2/open-math-agents/blob/3da1c38ce546631fe49e93f4aaec3a2037b220f9/reductions/Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R2.lean) and its parent H4 declaration. Lean checked that supplying H2 would close the primitive weight-19 branch. It did not prove H2. The first SAT block follows as shown below.

## The first SAT block

The theorem weight19ProfileSuppliesA1 takes the six five-point lines and the nineteen support points from the accepted profile. It indexes them as six rows and nineteen columns while retaining the corresponding original line and point. It checks that the columns cover precisely the original support, every row has five ones, and no two distinct rows share two ones. The last condition is the unique intersection of two lines, restricted to support points.

This is the unsorted A1 block in [Section 3.1 of the published SAT proof](https://arxiv.org/html/2012.04715v1#S3.SS1). It does not prove that a lexicographically restricted SAT instance covers every such matrix, or that any of these matrices is impossible to complete. The same six rows continue outside the support in A4.

## Outside the support: the A4 columns

For a point outside the nineteen-point support, the accepted profile gives d3 + 2*d5 = 4, where dj counts the incident lines that meet the support in j points. Lean proves d5 is at most two and rules out any three distinct five-point lines through such a point. Thus the remaining columns of these same six rows can only be empty, singletons, or pairs.

Lean also checks that two distinct lines meet in a unique point outside the support exactly when they do not meet inside it. In particular, for each pair of the six rows, A1 determines whether an A4 column contains that pair. This keeps the actual intersection point available rather than treating a compatible column as its witness. The next paragraph accounts for the remaining column patterns.

### Recovering the outside column counts

There are 92 outside points. The same six rows have six outside incidences each, for 36 in total. A two-one column occurs exactly once for each pair of rows that did not meet inside the support. On any row, its one-one columns are the six outside incidences minus the number of two-one columns that use that row.

Lean checks the resulting counts: if there are (d) two-one columns, there are (36 - 2d) one-one columns and (56 + d) empty ones. These rules determine the multiplicity of every column pattern without claiming that a column label is recoverable from the pattern alone. The reordering step below checks what follows from equal pattern counts.

### Reordering the outside columns

The theorem columnPatternBijection matches columns within each exact pattern. It combines those matches into a bijection between the complete column sets. The theorem a4PatternCountsGiveColumnPermutation specializes this to six rows and 92 columns: if the multiplicities agree for every subset of rows, there is a permutation of columns that preserves every Boolean entry with the row index held fixed. Equal column sizes alone do not suffice.

This checks the reordering step for A4. The next result proves the equal-multiplicity hypothesis from the same A1 block. It does not establish that the published SAT instances cover all possibilities.

### A1 determines A4 up to a column permutation

The theorem a4PatternCountsFromPairCounts checks that the paired patterns and the row totals force every remaining pattern count. For a singleton pattern on one row, subtract all paired patterns using that row from its row total. The empty pattern is then the total number of columns minus the nonempty patterns.

The theorem sameA1GivesA4Permutation makes the handoff explicit. Give it the same six-by-nineteen A1 block and two six-by-ninety-two A4 candidates. Each A4 row must have six ones; each column may have at most two; a pair pattern occurs once if those rows do not meet in A1 and otherwise not at all. Lean proves the candidates agree after a permutation of the outside columns alone. These are the row, column, and pair conditions derived above. This is uniqueness up to reordering, not existence of a completion or a proof that the SAT search exhausts all cases.

## The second SAT block

The theorem weight19ProfileSuppliesA2 takes the 37 three-point lines from the accepted profile. The columns use exactly the same nineteen support-point addresses as A1. The theorem checks all 37 row addresses, three ones per row, and that no A2 line is repeated from A1. No two distinct rows share two support points, whether both are in A2 or one is in A1 and one is in A2.

This is the unsorted inside block for the three-point lines in [Figure 1 of the SAT proof](https://arxiv.org/html/2012.04715v1#S2.SS3). The column counts are derived below. No SAT case is excluded by this step.

### The A2 column counts

For each of the same nineteen support points, let k be the number of ones in its A1 column. The theorem weight19A2ColumnCount proves that the corresponding A2 column has 9 minus 2k ones. It also proves that k is at most four. In particular, the only possible A2 column counts are nine, seven, five, three, and one. To use the accepted per-point identity, Lean checks that each row list covers its full intersection class and counts incidences at the original point address.

This recovers the inside A2 column totals in [Figure 1 of the SAT proof](https://arxiv.org/html/2012.04715v1#S2.SS3). It fixes how many entries are one in each column, not which rows contain them. The next section accounts for the one-point rows of A3.

## The one-point rows of A3

The theorem weight19ProfileSuppliesA3 extracts all 68 one-point lines on the same nineteen support-point addresses used by A1 and A2. Every row has exactly one one. The theorem weight19ProfilePointDegree checks that the three line classes through any point total eleven lines. On the support, this gives the A3 column count: subtract the A1 count k and the A2 count 9 minus 2k from eleven to get k + 2.

The theorem weight19A3ColumnCount checks this for each original column address and the actual row lists. It recovers the A3 inside-column totals in [Figure 1 of the SAT proof](https://arxiv.org/html/2012.04715v1#S2.SS3). No SAT case is excluded here.

### The one-point rows are fixed up to order

The theorem onePointRowsUnique proves that two one-point blocks with equal column totals differ only by a permutation of the rows. Each row places its single one at a unique point address. Equal totals let us match the rows at each address, then join those matches into a single row permutation.

The theorem weight19A3Unique applies this to two A3 candidates with the same addressed A1 and column totals k + 2. It leaves all nineteen column addresses fixed. This is uniqueness up to row order, not existence of a completion.

### The outside columns of A5

The theorem weight19OutsidePointAddresses enumerates exactly the 92 points outside the support, keeping their original addresses. The theorem weight19A5ColumnCount uses the six A4 rows and the same 37 three-point lines as A2. At any outside point where A4 has k ones, the incidence identity gives (A5 column count) + 2k = 4. Thus A4 has at most two ones and A5 has 4, 2, or 0 when k is 0, 1, or 2, respectively.

This fixes the column totals, not the placement of ones within those columns. No SAT case is excluded.

### The outside columns of A6

The theorem weight19A6ColumnCount uses the same 92 outside point addresses and the same 68 one-point lines as A3. Each point lies on eleven lines. For an A4 column count k, subtract its k lines and the 4 minus 2k lines of A5; A6 has k + 7 lines. Lean checks that the three counts sum to eleven and that A6 has 7, 8, or 9 ones, respectively.

This accounts for column totals, not the placement of the ones or exclusion of a SAT case.

### The outside row totals

The theorem addressedOutsideRowCount partitions each original line's incidences between the support and its complement. The theorem weight19PairedOutsideRowCounts applies this to the same line addresses on both sides: A1 pairs with A4, A2 with A5, and A3 with A6. Their outside counts are 6, 8, and 10, since the corresponding inside counts are 5, 3, and 1 and each line has eleven points.

This does not pick the outside entries or exclude a SAT case.

### The six blocks joined

The definition weight19JoinedEntry reads the six blocks as one matrix. Lines are indexed in groups of 6, 37, and 68, and points in groups of 19 and 92. The theorem weight19JoinedNoRectangle proves that the assembled address maps are bijective: each original line and point occurs exactly once. If two distinct rows both marked two distinct columns, their original lines would meet at two distinct original points. This contradicts unique line intersection even when the marked entries cross block boundaries.

This is the unsorted incidence matrix. It does not prove that the published list of top-block cases covers every possible matrix, or exclude any case.

### Sorting A1's columns without losing incidences

The definition a1ColumnKey reads a column as six bits, with the first row most significant. The theorem weight19SortA1Columns sorts those keys in descending order. The theorem weight19InsideRelabeling carries the same permutation through A1, A2, and A3, and leaves A4, A5, and A6 unchanged. Applying the inverse recovers every original entry. The theorem addressedRowCountUnderPermutation separately checks that the row totals do not change.

This proves only the column-sorting step of [the published A1 normalization](https://arxiv.org/html/2012.04715v1#S2.SS1). Simultaneous row and column sorting and coverage of the enumerated cases still need separate proofs.

### The first five columns

The theorem a1ColumnKeyAbove31 checks that a column key exceeds 31 exactly when its first entry is one. With the columns sorted by that key and five ones in the first A1 row, weight19SortedA1FirstFive places those ones exactly in the first five columns. The theorem weight19A2NoTwoInFirstFive then shows that no A2 line can mark two of those columns: it would meet the first A1 line in two original points.

This is the first-five-column restriction in [the A2 encoding](https://arxiv.org/html/2012.04715v1#S2.SS2), not a SAT exclusion.

### The six A2 prefix levels

The theorem a2PrefixPatternCounts checks that a prefix column total counts exactly the rows marked only in that column. Since the five singleton patterns are disjoint, the empty-pattern count is 37 minus the sum of their counts. The theorem weight19A2PrefixLevelSizes connects this to A1 on the original addresses: if column j has k_j ones in A1, its A2 singleton pattern occurs 9 minus 2k_j times. The empty-pattern count is what remains among all 37 A2 rows.

This accounts for the sizes of the levels in [the A2 encoding](https://arxiv.org/html/2012.04715v1#S2.SS2). It does not fill the remaining fourteen columns or exclude a SAT case.

### Grouping A2 without losing its A5 rows

The theorem a2GroupPrefixRows sorts the 37 A2 rows by their first five entries. Each single-mark level is contiguous, ordered by its marked column from left to right, with the empty level last. The theorem weight19MiddleRowRelabeling applies the very same permutation to A5. The theorem weight19A2RowsGrouped checks that the inverse recovers the entire original matrix, with point addresses and the other two row groups unchanged.

This describes the level order, not how to complete or prune a level.

### Marks still needed on each A2 row

The theorem a2SplitRowCount separates the five prefix addresses from the fourteen remaining addresses and checks that their mark counts add back to the whole row count. The theorem weight19A2SuffixRowCount then checks that the remaining columns carry two marks on a row with a prefix mark, and three on a row with no prefix mark.

These are row totals, not placements.

### The remaining A2 completion problem

A2SuffixConstraints states the local problem on 37 by 14 unknown bits, with A1 and the first five A2 columns fixed. It requires row totals, the A1-derived totals in both sets of columns, and the no-shared-pair rules within A2 and between A1 and A2. The join reads every entry at its original column. The inverse splits any full A2 back into the same five and fourteen columns.

The theorem weight19A2CompletionIff proves both directions: a locally valid completion of the fourteen columns gives a locally valid full A2 with that prefix, and every such full A2 supplies a completion. This neither establishes that a completion exists nor extends one to a plane.

### Boolean clauses for forbidden shared pairs

The clause constructors a2WithinClause and a2AcrossClause address the unknown bits by A2 row and suffix column. For any forbidden rectangle, a fixed zero makes the clause unnecessary, and a fixed one needs no variable. The emitted clause requires at least one remaining entry to be zero. An empty emitted clause records a contradiction entirely among fixed entries; it is not an omitted clause.

Lean checks that these clauses are equivalent to the no-shared-pair constraints within A2 and between A1 and A2.

### Boolean tests for the exact totals

The threshold test a2AtLeastBits follows the original addressed bits one by one. The exact test requires that the target threshold is reached and the next one is not. Lean checks the row totals across prefix and suffix and the column totals on both sets of addresses. The theorem a2BooleanChecksIffSuffixConstraints joins these tests with the verified forbidden-pair clauses and proves equivalence to the local A2 completion constraints.



### SAT clauses for the exact totals

Each counter bit means that a suffix of the addressed bit list reaches a specified threshold. Four clauses check one counter step: the threshold stays the same on a zero and falls by one on a one. Unit conditions set the zero threshold, the empty-list boundary, and the required final thresholds k and k + 1.

Lean proves that any satisfying wire assignment reports the true count, and constructs a satisfying assignment for every input with the correct count. The row and column corollaries connect these clauses to the original A2 totals.

### Reversible SAT variable numbers

Numbers 1 through 518 name the original suffix cells in row order. Numbers 519 through 4,218 name the row counters; 4,219 through 12,160 name the column counters. The grid reserves a column counter even for each fixed prefix column; not every reserved number is needed by a given instance. Zero and numbers beyond the grid are rejected.

Lean checks that the ranges do not collide, that decoding an encoded address recovers it, and that numbers within the reserved range round-trip. This preserves the route from solver numbers back to original suffix entries and to the separate auxiliary bits.

### One emitted and replayed DIMACS fixture

The [fixture](a2-fixture/A2Fixture.json) fixes one synthetic A1 and one five-column A2 prefix. It is not one of the published SAT cases. The [numbered clauses](a2-fixture/A2Fixture.cnf.gz) reserve 12,160 IDs and contain 91,290 clauses. Lean checks the sign-and-address round trip in a2SignedLiteralRoundTrip. Separately, the [replay script](a2-fixture/emit_a2_fixture.py) reads the generated DIMACS and compares the complete decoded clause multiset against a symbolic reconstruction, including fixed-bit substitution and the exact-count gates. The [replay receipt](a2-fixture/A2FixtureReplay.json) records the uncompressed SHA-256.

Replay from this directory with Python 3:

```sh
python a2-fixture/emit_a2_fixture.py
```

The emitter and fixture replay are executable evidence, not Lean proofs of the Python program.

### Checked UNSAT for the synthetic fixture

CaDiCaL 2.1.2 reported UNSAT on the exact 91,290-clause DIMACS file. The [Lean replay](a2-fixture/CheckA2FixtureLRAT.lean) preserved the original DIMACS numbers and clause order and accepted all the way to a contradiction in the LRAT trace. The [receipt](a2-fixture/A2FixtureUNSATReplay.json) pins both digests and the 1,550,421-action trace. The proof checker ran as a Lean program; this records an executable replay rather than a kernel reduction of the full trace. The wrapper also typechecks the theorem connecting acceptance to unsatisfiability of the parsed CNF.

The 263 MB uncompressed certificate is reproducible rather than committed. From this directory, using Lean 4.33.1 and CaDiCaL 2.1.2:

~~~sh
python a2-fixture/replay_a2_lrat.py PATH_TO_CADICAL OUTPUT_DIR
~~~

The result rules out only this fixed synthetic A1 and prefix's local A2 completion. It is neither an exclusion of a published case nor a Lean proof of order-10 nonexistence.

### The first published A1 record

The input is line 1 of a1.recorded in the [authors' weight-19 A1 archive](https://zenodo.org/records/4310317), not the synthetic A2 fixture. An archive variable names one original cell as 100 times its one-based row plus its one-based column. [Lean](published-a1/PublishedA1Addresses.lean) checks the round trip for all 114 cell addresses, five marks per row, at most one shared point for distinct rows, and the exact five leading marks in the first row.

The [archive audit](published-a1/pin_published_a1.py) checks the labeled row and column permutations and their inverse. The archive's 5,660 base clauses are the ordered prefix of the 9,026-clause check file, and clause 5,661 negates exactly the 30 positive variables of this representative. The [receipt](published-a1/PublishedA1Replay.json) pins the archive, record, CNF, and proof digests.

This pins an A1 representative to its archived blocking clause. The following replay concerns the entire archived check file, not exclusion of this representative as a plane.

### The archived A1 certificate replay

[DRAT-trim](https://github.com/marijnheule/drat-trim/tree/2e3b2dc0ecf938addbd779d42877b6ed69d9a985) accepted the authors' original a1.proof against the exact 9,026-clause a1.check.cnf and emitted LRAT. The unmodified LRAT passed the separate lrat-check executable. The compact checker in Lean requires consecutive derived clause IDs, so [normalization](published-a1/normalize_archived_lrat.py) renumbers derived IDs and their references only. Input clause IDs and all literal numbers stay unchanged. The [Lean replay](published-a1/CheckPublishedA1LRAT.lean) accepted that trace against the same ordered input clauses. Its soundness theorem connects checker success to unsatisfiability of the parsed CNF. The [receipt](published-a1/A1ArchivedCertificateReplay.json) pins the input, original proof, and both converted traces. This is an executable replay using Lean's verified checker, not a kernel reduction of the full trace. The [compressed LRAT](published-a1/A1ArchivedLean.lrat.gz) is a conversion of the authors' certificate from [Zenodo 4310317](https://doi.org/10.5281/zenodo.4310317), licensed [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

~~~sh
gzip -dc published-a1/A1ArchivedLean.lrat.gz > A1Archived.lrat
lean --trust=0 --run published-a1/CheckPublishedA1LRAT.lean /path/to/a1.check.cnf A1Archived.lrat
~~~

The result is that the archived CNF with its blocking clauses is unsatisfiable.

### Every archive blocker and isomorphism label

The [Lean replay](published-a1/CheckA1ArchiveCoverage.lean) and [independent Python audit](published-a1/audit_a1_classes.py) matched each of the 3,366 blockers to its exact archived matrix in order. They checked each of the 3,300 rejected matrices against a recorded representative by verifying the supplied row and column permutations. Python independently checked all 720 row orders per representative, comparing the complete column multiset at each order; the 66 recorded representatives are pairwise nonisomorphic. The [class audit receipt](published-a1/A1ArchivedClassAudit.json) retains the member digests and counts.

Lean also proves why a blocker excludes exactly that marked matrix when each row has five marks, and why equality after relabeling transports the original addresses. The bulk archive replay was executed, not reduced as one kernel proof.

The archived blocked CNF is unsatisfiable and its blockers and equivalence labels are accounted for. The remaining bridge is to prove that every admissible geometric A1 can be represented by a satisfying assignment of the archived base CNF. This does not rule out a weight-19 plane.

## What still has to rejoin

The [published SAT proof](https://arxiv.org/abs/2012.04715) and the [certificate archive](https://uwaterloo.ca/mathcheck/download/projective-plane-proofs) supply separate evidence. The path from the Lean incidence hypotheses to the precise Boolean instances, the coverage of their cases, and a Lean-checked use of the necessary exclusions are not established by this file. Keep the full order-10 goal open.

## Replay

This standalone file was checked with Lean 4.33.1 and the Mathlib checkout used by [Formal Conjectures at revision `9097e2f`](https://github.com/google-deepmind/formal-conjectures/commit/9097e2f90e66d2f6244209cb1c07f7120d17ec53). From that checkout, after preparing its dependencies:

```sh
lake env lean --trust=0 /path/to/Order10RowCombinations.lean
```

The ninety-six named declarations report only `propext`, `Classical.choice`, and `Quot.sound`. This file is not part of the Signal Y default build. No Left to Solve result or submission is claimed.

## The geometric A1 and the published base formula

The theorem geometricA1AdmitsArchiveSchema constructs one pair of reversible point and line permutations that meets both lexicographic orders, with the incidence constraints intact. It gives threshold bits for the row counters and equality-of-prefix bits for the lex gates. The [author's A1 SAT generator](https://zenodo.org/records/4310317) is the source for the four clause families.

The [clause-map replay](published-a1/match_a1_base_formula.py) matched 2,565 intersection clauses, 2,532 exact-row-count clauses, 288 column lex clauses, and 275 row lex clauses to the pinned original CNF. It evaluated the original 5,660 clauses on witness assignments for all 3,366 archived matrices. This is an exact byte-pinned comparison of clause multisets run as an executable check, not a Lean proof about the Python parser. Together these are the geometric-to-encoding handoff; the coverage conclusion still needs to be joined as a Lean theorem.

## The A1 coverage theorem

In [A1GeometricCoverageJoin.lean](published-a1/A1GeometricCoverageJoin.lean), a blocker is false exactly when its 30 marks describe the normalized matrix, with both matrices having five marks per row. Assuming the same base and ordered blockers accepted by the LRAT checker, a satisfying base assignment cannot avoid every blocker. The theorem composes the corresponding record's permutations with the inverse of the geometric A1's sorting permutation.

The checked theorem takes an explicit base-realization proof, the checker success on the CNF with those exact ordered blockers, and the record shape and class assignments. We have executable evidence for the pinned archive correspondence, but we have not supplied the concrete data and all its witnesses to this theorem in the Lean kernel. No weight-19 exclusion follows from A1 coverage alone.
