# Line-pencil intersection: separate the two counts

[Original question (MathOverflow 73734)](https://mathoverflow.net/questions/73734): Let (S) consist of points lying on at least one line in each of (9n) pencils. The centers are not all collinear and each pencil has at most (n) lines. The question asks for a uniform linear bound on (|S|).

## The affine count checked here

Choose two different centers (a,b), their joining line (d), and a center (c) off (d). This uses collective noncollinearity.

- If (d) is not in both of the first two pencils, the two readings are distinct at every common point. Two distinct lines cannot meet at two points, so the ordered pair of lines identifies at most one point. There are at most (n^2) pairs.
- If (d) is in both pencils, an off-(d) point cannot use it in either reading. There are at most ((n-1)^2) such ordered pairs.
- For points on (d), every line from the third pencil is different from (d), because the third center is off (d). Such a line supplies at most one point on (d), for a total of at most (n).

Thus (|S|le n^2): in the second case ((n-1)^2+nle n^2). The only geometric input is line incidence. [PencilSplit.lean](PencilSplit.lean) proves the three-pencil count and its consequence for any noncollinear family. It does not prove a linear bound.

## What the stronger catalog result establishes

The [accepted catalog proof](https://github.com/lefttosolve2/open-math-agents/pull/174012) proves a linear bound, with (C=40{,}000{,}000) in the [pinned proof](https://github.com/lefttosolve2/open-math-agents/blob/510e2f00da73563127ffc607282423312f950491/proofs/mo-73734.lean#L1792-L1887). It uses all (9n) **distinct** centers and bounds the incidences contributed by lines containing many of the common points. The catalog still marks its statement for review. Our independent replay is the elementary quadratic argument, not a rerun of that catalog proof.

## Why distinct centers matter

If labels may repeat, the linear conclusion is false. In the real affine plane (u+v+w=1), normalize the triples ((2^i,2^j,1)) for (0le i,j<m) by their positive coordinate sums. The (m^2) points stay distinct because (u/w=2^i) and (v/w=2^j) recover the two indices. Lines fixing (v/w) run through ((1,0,0)), lines fixing (u/w) through ((0,1,0)), and lines fixing (v/u=2^{j-i}) through ((0,0,1)). These noncollinear centers need only (m,m,2m-1) lines. With (n=2m), repeating the centers and their pencils gives (9n) pencils while retaining all (m^2) points. Even requiring distinct pencil families does not suffice: add a different extra line to each copy at a center. This construction is a paper argument, not part of the Lean file in this checkpoint.

## Replay

Lean 4.33.1; Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`.

```sh
lake env lean --trust=0 -j1 PencilSplit.lean
```
