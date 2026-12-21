# The nine-point ternary witness

The [source answer](https://mathoverflow.net/questions/491610/a-question-about-m-general-sets-in-mathbbf-qn)
gives nine points in the three-dimensional ternary space. In the original
coordinates they are exactly the graph of

    F(x,y) = 2 − ((x−1)² + (y−1)²)  modulo 3.

[TernaryExtension.lean](TernaryExtension.lean) checks the given point set,
the graph identity, the absence of a full line in the nine points, and
the exact count of **two distinct completed lines at every one of the
18 outside points**.

## What identifies a line?

An affine line through p with nonzero direction d has precisely the
points p, p + d, and p − d. Lean checks the equality with the image of
the three scalar parameters. A completed line must contain p, because
the original set has no full line. The enumeration therefore starts
at p with every nonzero direction. It stores each line as a set, so
opposite directions do not count twice, and checks that this enumeration
agrees with the completed-flat condition even when the line was
originally described from another point.

For instance, at p = (0,0,1), the two old pairs are
{(1,1,2), (2,2,0)} and {(1,2,1), (2,1,1)}. The Lean proof checks those
exact two lines, not just their count.

## Why two?

For an outside point (u,z), with u its two horizontal coordinates, put
r = F(u) − z. A horizontal displacement w can give two graph points
opposite one another about (u,z) exactly when the sum of the squares of
w's two coordinates is r. This follows by adding F(u+w) and F(u−w);
the linear terms cancel. For either nonzero value r in the ternary
field there are four such displacements, or two opposite pairs.
The vertical displacement is determined by the graph height. For a
point on the graph, a sum of squares of zero forces w to be zero,
and then there is no nonzero line direction. This explains the finite
counts; the Lean file checks them exhaustively without native evaluation.

For this ternary witness a dependent triple is the whole line, so it
answers both existence readings. It says nothing about coincidences
between those readings in larger fields.

Replay from a mathlib checkout with Lean 4.33.1 and mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`:

```sh
lake env lean --trust=0 /path/to/TernaryExtension.lean
```
