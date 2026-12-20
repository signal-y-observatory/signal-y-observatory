# Erdős 723: projective planes of order at most 11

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

The [published classification](https://arxiv.org/html/2012.04715v1#S2.SS2) distinguishes oval, 16-type, and primitive weight-19 words. Lean now rules out weight 8. Pick one support point of a nonzero even row combination. Each of the eleven lines through it must contain another support point because its intersection with the word is even. The second points are distinct because two points determine a unique line. Including the starting point gives at least twelve. Adding a line to an odd combination gives an even one, so the eleven-point intersection of a weight-19 word is impossible. The weight-12 and weight-16 branches remain open here; the next step is to show that a weight-12 support is a hyperoval (every line meets it in zero or two points).

## What still has to rejoin

The [published SAT proof](https://arxiv.org/abs/2012.04715) and the [certificate archive](https://uwaterloo.ca/mathcheck/download/projective-plane-proofs) supply separate evidence. The path from the Lean incidence hypotheses to the precise Boolean instances, the coverage of their cases, and a Lean-checked use of the necessary exclusions are not established by this file. Keep the full order-10 goal open.

## Replay

This standalone file was checked with Lean 4.33.1 and the Mathlib checkout used by [Formal Conjectures at revision `9097e2f`](https://github.com/google-deepmind/formal-conjectures/commit/9097e2f90e66d2f6244209cb1c07f7120d17ec53). From that checkout, after preparing its dependencies:

```sh
lake env lean --trust=0 /path/to/Order10RowCombinations.lean
```

The twenty-four named declarations report only `propext`, `Classical.choice`, and `Quot.sound`. This file is not part of the Signal Y default build. No Left to Solve result or submission is claimed.
