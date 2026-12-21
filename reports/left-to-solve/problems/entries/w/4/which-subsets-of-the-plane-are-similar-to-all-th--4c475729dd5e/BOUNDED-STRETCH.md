# A bounded set cannot keep a noncollinear shape under every affine image

Take a bounded planar set S that contains a noncollinear triple. Stretch it
horizontally by a factor t, leaving the vertical coordinate unchanged. For
large enough t, the stretched set is not similar to S.

- **Affine move:** (x, y) goes to (tx, y), with t > 1. This multiplies the
  signed doubled area of every triangle by t.
- **Similarity test:** a similarity multiplies squared distances by a
  single number u > 0. It must then multiply squared doubled triangle
  areas by u². The latter follows from the three squared side lengths,
  so the argument even rules out such a distance-rescaling map onto the image.
- **Witnesses:** take a pair of points with positive squared horizontal
  separation d and a triple with positive squared doubled area A. The
  triple guarantees that a pair with different x-coordinates exists.
  Take M > 0 bounding all original squared distances. Squared doubled
  triangle areas are then at most M².

## Why the two demands conflict

If a similarity maps S onto the stretched set, the stretched pair must
have preimages in S. Its squared distance is at least t²d, so t²d ≤ uM.

The image of the original triangle under that similarity has squared
doubled area u²A. Every triangle in the stretched set comes from a
triangle of S, so its squared doubled area is at most t²M². Thus
u²A ≤ t²M². Combining the two inequalities gives t²d²A ≤ M⁴.

Take t = 1 + M⁴/(d²A). This t is greater than 1 and gives
t²d²A > M⁴. The same scale cannot satisfy both demands.

[AffineStretch.lean](AffineStretch.lean) checks the obstruction over the
real plane. Boundedness is stated as a positive uniform bound on squared
pairwise distance. The proof does not require S to be closed, convex, or
measurable. It does not cover unbounded sets.
