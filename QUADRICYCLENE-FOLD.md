# 1,7-Quadricyclene: projection of a carbon cage

The carbon graph uses the [tetracyclo[3.2.0.0²,⁷.0⁴,⁶]hept-1(7)-ene numbering](https://doi.org/10.1021/ja00506a038), with edge 1–7 marked as the alkene edge. The seven points in the [Lean file](verification/mathlib/StrainedCageFolds.lean) are integer labels, not molecular coordinates. [Ding et al.](https://doi.org/10.1038/s41557-025-02055-9) report experimental trapping of this intermediate and calculated bonding and geometry. The labels do not model those calculations.

| Carbon vertices | Carbon edges | On the middle plane | Distinct planar readings |
| ---: | ---: | ---: | ---: |
| 7 | 10 | 3 | 5 |

Keeping `(x,y)` gives three singleton readings and two reflected pairs. Reflection exchanges vertices 1 and 7 and vertices 5 and 6, fixes the other three, and preserves the listed edges. For the marked edge, vertex 1 is labeled `(0,0,-1)` and vertex 7 is labeled `(0,0,1)`. Both have the reading `(0,0)`. Their directed difference is `(0,0,2)`, so the planar reading discards that difference. A side bit distinguishes those two endpoints. Across the full model the retained signed height takes one of three values: `−1, 0, +1`.

Lean checks the counts, reflection of the edge list, and recovery from reading and height. The common-translation and projection rules come from the same file as the [cubene example](CUBENE-FOLD.md). These are graph and coordinate checks, not a measurement or prediction of alkene geometry.

~~~sh
lean --trust=0 verification/mathlib/StrainedCageFolds.lean
~~~
