# Intersection of pencils in the plane

## Original question

- [Original source](https://mathoverflow.net/questions/73734)
- [Catalog statement and accepted proof](https://lefttosolve.com/p/mo-73734)
- [Pinned catalog Lean statement](https://github.com/lefttosolve2/open-math-agents/blob/3211839da681b6e2eb741bb15065194e640d95f4/statements/mo-73734.lean)

Do (9n) pencils with noncollinear centers and at most (n) lines each have only (O(n)) common points?

## Affine shape

**Shape:** Line incidence. Choose the line joining two centers. Away from it, two distinct line readings identify at most one common point. On it, use the pencil centered off that line.

## Current checkpoint

[Lean](PencilSplit.lean) verifies the split and the resulting quadratic upper bound (n^2). The [proof notes](PENCIL-SPLIT.md) compare this with the catalog's already accepted linear bound for distinct centers and give a paper counterexample if centers may repeat. Statement review is separate from proof acceptance.

## Next checkpoint

Formalize the repeated-center counterexample if we want both readings checked in Lean. The quadratic result does not solve the linear-bound question.
