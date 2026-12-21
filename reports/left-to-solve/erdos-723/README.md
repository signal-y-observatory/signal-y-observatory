# Erdős 723: Projective planes of order at most 11

**Problem.** Prove in Lean that every finite projective plane of order at most 11 has prime-power order. This is the [bounded catalog problem](https://lefttosolve.com/p/Erdos723.erdos_723.variants.leq_11), not the full prime-power conjecture.

**What remains.** Rule out order 10: no 111-by-111 point–line incidence matrix has eleven marks in every row and column, exactly one common mark for each pair of rows, and exactly one for each pair of columns. The catalog already handles the arithmetic and order 6. The nonexistence proof for order 10 is published; the task here is to check the argument in Lean.

## Proof map

| Step | Status |
| --- | --- |
| [Reduce order 10 to codeword weights 15, 16, and primitive 19](https://lefttosolve.com/p/Erdos723.erdos_723.variants.leq_11.R1.H2) | Checked in the catalog |
| Exclude weight 15 | Checked in the catalog |
| Exclude weight 16 | Open in Lean |
| [Classify the intersections in primitive weight 19](https://github.com/lefttosolve2/open-math-agents/pull/174042) | Checked: six lines meet the 19 points in five, 37 in three, and 68 in one |
| Cover all possibilities for the first six rows (A1) by 66 classes | Geometry checked; archive replayed; joining the concrete archive to the Lean theorem is still open |
| Extend those classes through the next rows (A2) and exclude all remaining tables | Open in Lean |

## Current checkpoint: A1

The six rows make a 6-by-19 block with five marks per row and no all-marked rectangle. [Lean checks](published-a1/A1GeometricHandoff.lean) that it can be relabeled to satisfy the four families of constraints. The [clause audit](published-a1/A1BaseClauseMap.json) matches those families to all 5,660 base clauses. The [certificate replay](published-a1/A1ArchivedCertificateReplay.json) and [blocker audit](published-a1/A1ArchivedClassAudit.json) check the published enumeration separately. The [coverage theorem](published-a1/A1GeometricCoverageJoin.lean) shows how those inputs would imply the 66-class result; it does not yet supply the concrete inputs inside Lean.

[Numbered A1 variables](published-a1/A1NumberedVariables.lean) now gives a single Lean assignment with the witness values at the original variable addresses. Lean proves it satisfies the numbered rectangle clauses (2,565 of the 5,660 clauses by the separate archive audit).

**Next:** Prove the same for the numbered row-total and row/column ordering clauses. Then use the exact archive and label witnesses in the coverage theorem. A1 coverage narrows primitive weight 19; it does not rule it out.

[Incidence lemmas](Order10RowCombinations.lean) · [Full technical record](PROOF-LEDGER.md)

Nothing has been submitted to Left to Solve.
