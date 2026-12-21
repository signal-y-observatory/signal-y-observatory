# Which witness columns lose a count?

The [upstream interior count](https://github.com/lefttosolve2/open-math-agents/blob/3211839da681b6e2eb741bb15065194e640d95f4/proofs/mo-248225.lean#L404-L467) keeps the original cover and its private points fixed. A polygon P's column is the vertical line through its private point. Let H be the set of original polygons meeting that column and D the polygons already accounted for. The remaining count is the number of polygons in H that are not in D. It counts polygons, not witness points on the line.

Choose a polygon Q not yet in D. Put it into D without moving any witnesses or removing anything from the original cover:

| Original column | Change in the remaining count |
| --- | --- |
| Meets Q | Decreases by exactly one |
| Does not meet Q | Unchanged |

In particular, Q need not contain P's private point. It only has to meet the same vertical line, possibly at a different height. The smaller problem keeps only the witnesses whose columns meet Q and leaves Q itself out of that group. Returning from the smaller group adds at most one witness, Q's own.

[ColumnBudget.lean](ColumnBudget.lean) checks both cases, the return to the larger group, and the recursive condition: if the old count was at most r + 1, every retained column has count at most r. Adding one to the size of D while reducing the residual budget by one preserves the bound on their sum. The proof is purely finite incidence; it does not need the geometric gap argument.

## Next checkpoint

For each retained witness, find its vertical gap between the polygons already counted, using the square edges where needed. Explain how the upstream argument groups those gaps and counts a group using lines that cross them.
