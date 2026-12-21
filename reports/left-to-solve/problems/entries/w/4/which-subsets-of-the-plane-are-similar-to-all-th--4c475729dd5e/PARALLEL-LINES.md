# One similarity for an arbitrary family of parallel lines

Start with the horizontal lines y = r for r in any set of offsets. Every
line is present in full. The offsets may be finite, infinite, irregularly
spaced, or empty.

An invertible affine map A has translation C and columns U = (a,c) and
V = (b,d). Let N = |U|², D = det(U,V) and U⊥ = (−c,a). Split the second
column into a part along the lines and a part across them:

    V = m U + ℓ U⊥,    m = (U · V)/N,    ℓ = D/N.

Both N and D are nonzero. The similarity G(x,y) = C + ℓ(xU + yU⊥) has
orthogonal columns of the same length. It equals A after the change

    T(x,y) = (ℓx − my, y).

T never changes a line's label y. On each whole line it is onto: the
inverse horizontal coordinate is (x + my)/ℓ. So G and A give identical
images for every line and every chosen set of offsets. **G is chosen
from A before the offsets are chosen.**

The signed normal reading of an image point, measured from C with
normal U⊥, is D times its original offset. The same factor applies to
every offset difference; no line receives a separate scale. For example,
the shear A(x,y) = (x+y,y) shifts points along their lines but leaves each
whole horizontal line unchanged.

[ParallelLines.lean](ParallelLines.lean) checks the common similarity,
normal reading, and exact set-image equality for arbitrary offsets. This
is the line-product example from the
[original question](https://mathoverflow.net/questions/375339/which-subsets-of-the-plane-are-similar-to-all-their-affine-images).
The argument does not apply to independently chosen partial lines.

To replay, follow the two-file procedure in
[the bounded classification](BOUNDED-CLASSIFICATION.md), substituting
`ParallelLines.lean` for the final file.
