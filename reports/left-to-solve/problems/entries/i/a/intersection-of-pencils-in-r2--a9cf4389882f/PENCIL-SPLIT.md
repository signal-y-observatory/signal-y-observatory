# Line-pencil intersection: separate the two counts

[Original question (MathOverflow 73734)](https://mathoverflow.net/questions/73734): Let S consist of points lying on at least one line in each of 9n pencils. The centers are not all collinear and each pencil has at most n lines. The question asks for a uniform linear bound on the number of common points.

## The affine count checked here

Choose two different centers a and b, the line d joining them, and a center c off d.

- If d is not in both of the first two pencils, the two readings are distinct at every common point. Two distinct lines cannot meet at two points, so each ordered pair identifies at most one point. There are at most n² pairs.
- If d is in both pencils, an off-d point cannot use it in either reading. There are at most (n−1)² such ordered pairs.
- For points on d, every line from the third pencil is different from d: its center is off d. Each line supplies at most one point on d, for a total of at most n.

Thus there are at most n² common points: in the second case (n−1)²+n ≤ n². The only geometric input is line incidence. [PencilSplit.lean](PencilSplit.lean) proves the count and its consequence for any noncollinear family. It does not prove a linear bound.

## What the stronger catalog result establishes

The [accepted catalog proof](https://github.com/lefttosolve2/open-math-agents/pull/174012) proves a linear bound for **distinct** centers, with constant 40,000,000 in the [pinned proof](https://github.com/lefttosolve2/open-math-agents/blob/510e2f00da73563127ffc607282423312f950491/proofs/mo-73734.lean#L1792-L1887). It uses all 9n distinct centers and bounds the incidences contributed by lines containing many of the common points. The catalog still marks its statement for review. The local Lean files are independent checks, not a replay of that catalog proof.

## Why distinct centers matter

If center labels may repeat, the linear conclusion is false. In the affine plane u+v+w=1, take the triples (2ⁱ, 2ʲ, 1) for 0 ≤ i,j < m and divide each by its positive coordinate sum. The resulting points stay distinct because u/w and v/w recover the two powers. Lines fixing v/w run through (1,0,0), lines fixing u/w through (0,1,0), and lines fixing v/u through (0,0,1). These three noncollinear centers need at most m, m, and 2m−1 lines respectively.

[RepeatedCenters.lean](RepeatedCenters.lean) checks the full counterexample. For any proposed constant K it sets m=2K+1 and n=2m. Lean checks exactly 9n indexed pencils, that the centers are not all collinear, and that every pencil has at most n genuine affine lines through its center. The grid injects into the common intersection, giving at least m² > Kn common points. The construction repeats pencils as well as centers; on paper, one can also make the pencil families distinct by adding a different extra line to each copy.

## Replay

Lean 4.33.1; Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. Both checks use the standard Lean axioms.

```sh
lake env lean --trust=0 -j1 PencilSplit.lean
lake env lean --trust=0 -j1 RepeatedCenters.lean
```
