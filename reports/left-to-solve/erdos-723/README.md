# Erdős 723: Rule out an order-10 projective plane

**Problem.** Prove in Lean that no projective plane of order 10 exists: there is no incidence table with 111 points and 111 lines, eleven incidences per point and per line, and exactly one common line for each pair of points and one common point for each pair of lines.

This closes the remaining order-10 step for the [orders-through-11 variant](https://lefttosolve.com/p/Erdos723.erdos_723.variants.leq_11). That variant asks whether a finite projective plane of order at most 11 must have prime-power order. It does not ask about order 12 or the full prime-power conjecture.

## Map

```text
Orders through 11: prime-power order
├─ arithmetic and order 6                    checked in the catalog
└─ order 10: no such incidence table        open
   └─ checked reduction: one of three codeword cases must occur
      ├─ weight 15                          exclusion checked in the catalog
      ├─ weight 16                          exclusion open in Lean
      └─ primitive weight 19                exclusion open in Lean
         ├─ intersection profile           checked
         ├─ A1: six rows on the 19 points   geometric block checked
         │  ├─ geometric A1 → clause families checked
         │  └─ archived CNF → 66 classes    certificate and archive records replayed
         └─ A2 coverage and final exclusions still need to be joined in Lean
```

The [order-10 incidence reduction](https://lefttosolve.com/p/Erdos723.erdos_723.variants.leq_11.R1.H2) gives the branch obligations. The [accepted primitive profile](https://github.com/lefttosolve2/open-math-agents/pull/174042) fixes the support and line classes; it is not a contradiction. The exclusions are published mathematics. The work here is to connect the evidence to the exact Lean theorem.

## Next checkpoint

**Join the geometric witness to the archived coverage theorem.** Lean now supplies both sorting permutations and witnesses for all four A1 clause families. An independent replay matched those families to all 5,660 clauses in the archived base CNF and checked the assignments for all 3,366 archived matrices. The remaining A1 step is to make the coverage conclusion from those pieces explicit in Lean.

A1 coverage narrows the primitive weight-19 case. It cannot close weight 19 without the A2 and final exclusions, and it cannot substitute for the separate weight-16 branch.

## What counts as done

Close the bounded target only when Lean checks the exact catalog theorem using the checked reductions and both remaining exclusions, without placeholders or new trusted assumptions. Executable certificate replays are evidence; until they are attached to the precise Lean claim, they are not the final proof. Nothing has been submitted to Left to Solve.

## Evidence

- [Lean incidence and block results](Order10RowCombinations.lean)
- [Geometric A1 and archive clause witnesses](published-a1/A1GeometricHandoff.lean) and [exact clause map](published-a1/A1BaseClauseMap.json)
- [Archived A1 certificate replay](published-a1/A1ArchivedCertificateReplay.json) and [3,366-blocker audit](published-a1/A1ArchivedClassAudit.json)
- [Technical record and earlier experiments](PROOF-LEDGER.md)
