# How the polygon-cover bound closes

The whole question stays fixed: bound the number of polygons in a finite minimal cover of the unit square when every line meets at most k polygons. The [upstream proof](https://github.com/lefttosolve2/open-math-agents/blob/3211839da681b6e2eb741bb15065194e640d95f4/proofs/mo-248225.lean#L404-L521) answers yes. The same cover and private points are used throughout the recursion.

1. **Start with the interior heights.** Retain the witnesses with heights strictly between 0 and 1. Keep D, the polygons already accounted for in the current branch, and a residual budget r on each retained witness column. If d is the size of D, then d + r ≤ k. Initially D is empty and r = k.
2. **Stop at zero.** Every retained witness stands in its own polygon, which is not in D. Its column therefore still meets at least one uncounted polygon. A zero residual budget means no retained witness is possible.
3. **Reduce by one.** If the branch budget is r + 1, pick any fresh polygon Q and group the witnesses whose columns meet Q. Add Q to D and leave its own witness out of that smaller group. The [column step](COLUMN-BUDGET.md) leaves residual budget r on the retained columns and preserves the combined budget. On returning, restoring Q contributes at most one witness. If the smaller branch admits at most F_k(r) witnesses, this group has at most m = F_k(r) + 1.
4. **Count the branch.** The [gap count](GAP-COUNT.md) gives at most (d + 1)² × 2 × k × m witnesses. Since d ≤ k, this gives the same upper bound for every branch:
   - F_k(0) = 0.
   - F_k(r + 1) = 2k(k + 1)² × (F_k(r) + 1).
5. **Return to the whole square.** The interior witnesses are bounded by F_k(k). The remaining witnesses lie on the bottom or top line, each of which meets at most k polygons. Every polygon has one chosen witness, so the bound is F_k(k) + 2k.

[CoverAssembly.lean](CoverAssembly.lean) checks the induction and the final sum from these component conditions. It does not reprove or replace the upstream geometry. The original planar existence question has a replayed proof; the bound is not claimed to be sharp.
