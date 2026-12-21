# Counting the interior gaps

Keep the square, its original covering family, the private points, and the limit k fixed. D is the set of polygons already counted in this branch. We count witnesses whose heights are strictly between 0 and 1, including those on a vertical edge of the square.

## Find the gap

Look along the vertical line through a private point. None of D contains that point. The closest point below and closest point above, using the bottom or top edge when needed, bound an open vertical segment that misses every polygon in D. Compactness gives the endpoints and convexity keeps each polygon's intersection with the column an interval. The square edges ensure that the open segment remains inside the square.

Group the gaps by the ordered pair of pieces that supply their endpoints, not by the endpoint coordinates. With d polygons in D, there are at most (d + 1)² pairs. A gap may have more than one valid pair; counting by a cover of groups still bounds the total.

## Cross the gaps

For a fixed pair, consider the region vertically below the lower piece and the region vertically above the upper one. Both are convex. They cannot overlap on any witness column in that group: the top of the lower region is strictly below the bottom of the upper region there.

If the regions never meet, the convex hulls of the lower and upper endpoints are already disjoint. If they meet at a point z, split the gaps by whether the column is at or to the left of z, or to its right. On the left, any common point of the two endpoint hulls has x-coordinate at most the rightmost witness column in the group. The segment from that point to z reaches that column while staying in the overlap, a contradiction. On the right, use the leftmost witness column in the same way. Thus the two endpoint hulls are disjoint within each group. Separating the hulls gives one line crossing the open gaps in that group. This is why the argument uses **at most two lines per endpoint pair**, not one line across all gaps.

## Count the witnesses

At a crossing, the point lies in the square but outside D. The original cover supplies a polygon Q outside D containing it. Q therefore meets both the crossing line and the witness column, even though it need not contain the private point.

There are at most k possible polygons on one crossing line. If each such Q meets the columns of at most m witnesses still being counted, one line counts at most k × m witnesses. Two lines give 2 × k × m per endpoint pair. The full interior count for the current branch is therefore at most (d + 1)² × 2 × k × m.

The [upstream proof](https://github.com/lefttosolve2/open-math-agents/blob/3211839da681b6e2eb741bb15065194e640d95f4/proofs/mo-248225.lean#L93-L402) establishes the geometric statements, including the construction of the open gaps and the separating lines. [GapCount.lean](GapCount.lean) checks the counting once those witnesses are supplied. It allows multiple valid labels without treating one fit as the unique source.

## Next checkpoint

Put the gap count together with [the column step](COLUMN-BUDGET.md): substitute the smaller-branch bound plus one for m, show where the recurrence starts, and restore the two horizontal boundaries to close the map.
