# Finite affine configurations

A common translation preserves equal differences. For a three-term progression, the two steps have the same displacement. In a ternary space, a line has exactly three points, so the cap condition forbids a full line. That gives a reusable relation, not a reusable conclusion about size, spectra, or how the set extends.

## How large can the set be?

- [All dimensions](https://lefttosolve.com/p/wp-cap-set): determine the largest cap size as a function of dimension. The listed theorem described a maximum using a maximum-size function. That does not determine its value. The catalog marked the formal statement as mismatched.
- [Dimension eight](https://lefttosolve.com/p/aist-cap-set-dimension-8): determine the actual value. The checked witness proves that a set of size 512 exists. An exact answer also needs an upper bound matching a valid lower bound. The catalog marked the lower-bound-only statement as mismatched, not the witness as false.

The dimension-eight case belongs under the size question. It is not another general-dimension result.

## What can be said about the spectrum?

The [large-spectrum checkpoint](../problems/entries/h/7/how-is-the-structure-of-spectrum-in-cap-sets-wit--78f44589a70c/README.md) separates the paper's disjoint translated frequency pieces and its affine-fiber argument from the catalog's global energy and cardinality estimates. The catalog proof does not prove the structural theorem or the contradiction. The [quotient energy identity](../problems/entries/h/7/how-is-the-structure-of-spectrum-in-cap-sets-wit--78f44589a70c/AffineFiberEnergy.lean) is now Lean-checked: nonzero spectral energy is normalized variance of affine fiber sizes. The [nested split](../problems/entries/h/7/how-is-the-structure-of-spectrum-in-cap-sets-wit--78f44589a70c/NestedFiberVariance.lean) separates variation between coarse slices from variation within them. The [sparse-slice estimate](../problems/entries/h/7/how-is-the-structure-of-spectrum-in-cap-sets-wit--78f44589a70c/SparseFiberBound.lean) bounds both the number of discarded slices and their total mass. The [Fourier removal check](../problems/entries/h/7/how-is-the-structure-of-spectrum-in-cap-sets-wit--78f44589a70c/FourierRemoval.lean) turns the removed mass into a bound on large coefficient changes. The [disjoint-piece bound](../problems/entries/h/7/how-is-the-structure-of-spectrum-in-cap-sets-wit--78f44589a70c/DisjointSpectrumPieces.lean) checks how many pieces can have at least half their frequencies affected. The [three-slice estimate](../problems/entries/h/7/how-is-the-structure-of-spectrum-in-cap-sets-wit--78f44589a70c/TernarySliceFourier.lean) bounds each nontrivial coefficient in a retained fiber from its three residue counts. The [selected-label energy bound](../problems/entries/h/7/how-is-the-structure-of-spectrum-in-cap-sets-wit--78f44589a70c/SpanFiberEnergy.lean) transfers large global coefficients above a span into an average lower bound on fiber energy.

## What happens when a point is added?

The [general-position extension question](https://lefttosolve.com/p/mo-491610) asks for constant, positive multiplicity over the outside points. The [whole-flat checkpoint](general-position-extension/README.md) checks that for field size greater than two only a ternary line can be completed. The catalog counts dependent subsets instead; the two counts agree for ternary lines but differ in general. The [nine-point witness](general-position-extension/TERNARY-WITNESS.md) has exactly two completed lines at each outside point. The [general pair count](general-position-extension/TERNARY-PAIR-COUNT.md) sums multiplicities without assuming they are uniform. The [size screen](general-position-extension/TERNARY-SIZE-SCREEN.md) leaves 9 and 14 in the 27-point space, and the [saturation check](general-position-extension/TERNARY-SATURATION.md) rules out 14. Only size 9 with multiplicity 2 is possible there.

## What if the forbidden pattern is three pairwise midpoints?

The [midpoint-triangle checkpoint](../problems/entries/a/e/a-variant-of-the-capset-problem--ea7142e08ff6/README.md) matches the forbidden configuration to the Lean statement. The original prints theta^p, which cannot hold uniformly in the dimension; the catalog proof addresses theta^n. The pinned proof of the dimension-dependent reading was independently replayed at trust level zero; OMA.solution does not depend on sorryAx. The [binary-cube proof](../problems/entries/a/e/a-variant-of-the-capset-problem--ea7142e08ff6/BinaryCube.lean) checks that the literal exponent fails already in characteristic three.

[Lean](AffineConfigurations.lean) checks the shared translation rule and proves that the three labeled midpoints recover the original three vertices when two is nonzero in the field. That holds coordinate by coordinate in the finite affine spaces here. This explains exactly what the midpoint reading preserves; it does not establish either size bound or solve the spectrum question.

Nothing submitted to Left to Solve.
