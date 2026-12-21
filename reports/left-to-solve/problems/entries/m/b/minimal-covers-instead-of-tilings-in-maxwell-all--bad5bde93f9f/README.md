# Minimal covers instead of tilings in Maxwell Allman's problem

[Original question](https://mathoverflow.net/questions/248225) · [Left to Solve](https://lefttosolve.com/p/mo-248225) · [Affine problem map](../../../../../PROBLEMS.md)

## Problem

A finite family of closed convex polygons covers the unit square. None can be
removed without uncovering a point of the square. No affine line meets more
than $k$ polygons, counting boundary contact. Is there a bound on the family
size that depends only on $k$? Overlap is allowed, and the square need only
be contained in the union. The higher-dimensional question is optional.

## Affine shape

Line incidence in the real affine plane. Keep the square and the budget $k$
fixed. For each polygon, keep a point in the square that lies in that polygon
and no other. This point witnesses that the polygon is necessary. A line
counts each polygon it meets once, whether or not it meets that polygon's
witness point.

## Upstream result

The pinned [statement](https://github.com/lefttosolve2/open-math-agents/blob/3211839da681b6e2eb741bb15065194e640d95f4/statements/mo-248225.lean#L18-L51)
and [proof](https://github.com/lefttosolve2/open-math-agents/blob/3211839da681b6e2eb741bb15065194e640d95f4/proofs/mo-248225.lean#L404-L521)
give an affirmative bound for that planar question. The proof counts
witnesses with heights strictly between 0 and 1 by recursion, then adds at
most $2k$ for witnesses on the two horizontal boundary lines. Its bound is
$F_k(k)+2k$, where $F_k(0)=0$ and
$F_k(r+1)=2k(k+1)^2(F_k(r)+1)$. This is the upstream result, not a new
solution from this checkpoint. The upstream proof replayed at trust level
zero with no dependence on the statement placeholder. [Replay notes](REPLAY.md).

## Local Lean check

[CoverWitness.lean](CoverWitness.lean) states the whole question as
`UniformBound` and proves that its negation is the fixed-$k$ unbounded-cover
alternative. It also checks:

- For a covering family, no polygon can be removed if and only if every
  polygon has a private point in the square.
- Chosen private points are distinct, and a line contains private points
  from at most $k$ polygons.
- The two horizontal boundary lines together account for at most $2k$
  chosen private points.

The private-point and boundary lemmas alone do not prove the interior count. The two-dimensional
coordinate model uses nondegenerate polygons. No claim about a sharp
bound or a higher-dimensional bound is made.

[ColumnBudget.lean](ColumnBudget.lean) checks the finite-incidence step used
inside the recurrence. A fresh polygon uses one unit on the witness columns
it meets and none on other columns. The smaller group fits the reduced
budget; returning to the original group adds at most one witness.
[Column budget and next checkpoint](COLUMN-BUDGET.md).


[GapCount.lean](GapCount.lean) checks the count once the crossing lines are
given. One line accounts for at most k times the maximum column count per
polygon. At most two lines are needed per endpoint pair in the upstream
geometry. [Gap argument](GAP-COUNT.md) explains why.

Replay in a mathlib checkout with Lean 4.33.1, mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`:

```sh
lake env lean --trust=0 /path/to/CoverWitness.lean
lake env lean --trust=0 /path/to/ColumnBudget.lean
lake env lean --trust=0 /path/to/GapCount.lean
```

## Bound assembled

[Bound assembly](BOUND-ASSEMBLY.md) links the interior base case, the
one-unit column step, the gap count, and the two boundary lines. With
those component conditions, [CoverAssembly.lean](CoverAssembly.lean) checks
the recursion and the final sum. It runs with Lean 4.33.1 alone.
The planar existence proof and its explanatory map are complete here.
No claim is made about the best possible bound.
