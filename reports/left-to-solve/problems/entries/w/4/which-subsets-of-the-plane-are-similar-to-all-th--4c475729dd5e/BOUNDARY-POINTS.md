# Keep the selected boundary points

Normalize the boundary to y = 0. Take any subset of that line, and choose
whether to include the whole upper side, the whole lower side, both, or
neither. This includes the open half-plane plus some boundary points, and
the complement of a line with some points on the line restored.

The parallel-line proof can slide points within a line. That is not enough
here: a slide might move a selected boundary point to an unselected one.

For an invertible affine map A, let U be its nonzero tangent column and
let V = mU + ℓU⊥ be its other column, with ℓ nonzero. Choose s = 1 if
ℓ > 0 and s = −1 otherwise, and let r = s/ℓ > 0. A single similarity G
has columns U and sU⊥ and the same translation as A. The relation is

    G = A ∘ T,     T(x,y) = (x − m(r y), r y).

The map T fixes every point (x,0) and maps each open side onto itself:
its second coordinate multiplies by a positive factor, and its inverse
recovers y first and then x. Thus A and G agree point for point on the
boundary and have identical images of either whole open side. Even an
orientation-reversing A is covered; s chooses the needed reflection.

[BoundaryPoints.lean](BoundaryPoints.lean) checks one similarity before
any boundary subset or choice of sides is specified. This verifies the
two boundary examples in the [original question](https://mathoverflow.net/questions/375339/which-subsets-of-the-plane-are-similar-to-all-their-affine-images).
It does not classify other unbounded sets.

To replay, use the two-file procedure in
[the bounded classification](BOUNDED-CLASSIFICATION.md), substituting
`BoundaryPoints.lean` for the final file.
