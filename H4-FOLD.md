# E8 to 600-cell direction fold

The input is the 240 roots of E8. The linear map is the first four rows of equation (1) in [Moxness, *The Isomorphism of H4 and E8*](https://arxiv.org/html/2311.01486v2#S1), with the common scalar factor omitted. The proof uses doubled input coordinates and represents an output coordinate a + bφ by the exact integer pair (a,b), where φ² = φ + 1.

| Stage | Count |
| --- | ---: |
| E8 roots | 240 |
| Linear images | 240 |
| Inner 600-cell vertices | 120 |
| Outer 600-cell vertices | 120 |
| Directions after shell normalization | 120 |

The two shells have squared radii 16 and 16φ² in the stored coordinates. The outer shell is φ times the inner shell. The inner shell matches the usual [600-cell coordinates](https://arxiv.org/html/2608.30285v1#S3.SS1) scaled by four, with odd rather than even permutations. Swapping two coordinate axes gives that reflected convention.

## An exact pair

In ordinary root coordinates take A = e₁ − e₈ and B = −e₁ − e₈. In the stored output units the map gives:

| Root | Linear image | Normalized image | Outer shell? |
| --- | --- | --- | --- |
| A | 4e₁ | 4e₁ | No |
| B | 4φe₁ | 4e₁ | Yes |

The original displacement is −2e₁. The linear map sends it to 4(φ − 1)e₁ in the stored output units, which is also the difference of the two linear images. That is a nonzero displacement. It is only the next operation, dividing the outer shell by φ, that makes the two readings equal. This normalization is not an affine map.

The retained shell bit tells whether to multiply the normalized image by φ. That recovers the exact image and identifies the source because the linear projection is injective on this finite root list. No bit is needed to separate these roots before normalization; the radii already separate them.

## Lean

The [standalone proof](verification/mathlib/H4DirectionFold.lean) checks the counts, the coordinate match to both 600-cells, recovery of all linear images from direction and shell bit, and the explicit pair and its displacement.

~~~sh
lean --trust=0 verification/mathlib/H4DirectionFold.lean
~~~

This is a finite check of the specified map and root set, not a claim that shell normalization preserves displacement, that the map is injective on the full E8 lattice, or that the underlying projection is new.