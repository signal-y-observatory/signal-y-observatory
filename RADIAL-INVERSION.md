# Radial inversion of a Hurwitz shell

The [24 Hurwitz units](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/86B0CEF17F5E3146F719DE1022EA61B5/S0008414X20000036a.pdf/ideal_uniform_polyhedra_in_mathbbhn_and_covolumes_of_higher_dimensional_modular_groups.pdf#page=24) consist of eight signed coordinate vectors and the sixteen vectors with four independently signed half-coordinates. Their coordinates are rational and their Euclidean norm is one. This example doubles those 24 points and inverts them in the unit sphere.

| Quantity | Result |
| --- | ---: |
| Outer points, squared radius 4 | 24 |
| Inverted points, squared radius 1/4 | 24 |
| Distinct squared-radius readings after inversion | 1 |
| Original points compatible with that reading, within this shell | 24 |

## Inversion and the reading

For nonzero p, the inversion is I(p) = p / ‖p‖². All outer points lie at radius 2, so I(p) = p/4 on this particular shell. Inversion itself does not merge points: the full inverted point can be inverted again. What loses information is recording only the squared radius ‖I(p)‖².

Take A = (2,0,0,0) and B = (0,2,0,0). Their inverted points are (1/2,0,0,0) and (0,1/2,0,0). Both give the reading 1/4. Retaining which unit direction the point came from, A/2 or B/2, distinguishes them. Multiplying the retained direction by 2 recovers the original. One bit could distinguish those two candidates, but not all 24 points in the shell.

## Displacement

The original difference is B − A = (−2,2,0,0). After inversion the difference is (−1/2,1/2,0,0), exactly (B − A)/4. The squared-radius readings have difference zero, so that scalar difference does not recover the vector difference.

This scale factor applies only to pairs in the radius-two shell. If B is replaced by (4,0,0,0), its inverted first coordinate is 1/4 rather than 1, and the inverted difference from A is −1/4 in that coordinate, not +1/2. Inversion across different radii is not an affine map.

## Lean

The [standalone proof](verification/mathlib/RadialInversion.lean) checks the exact rational coordinates, all 24 inverse and direction recoveries, the single radius reading, all 576 ordered displacement comparisons on the shell, and the off-shell counterexample.

~~~sh
lean --trust=0 verification/mathlib/RadialInversion.lean
~~~

Lean 4.36.0 checked the six statements with kernel evaluation or ordinary proofs. The example is a finite shell check. It does not classify inversions of the whole lattice or claim that the inverted points are Hurwitz integers. It differs from the [E₈ reflection fold](E8-FOLD.md): there the fold identifies two roots; here the inversion stays one-to-one and only the radius reading merges sources.
