# Every invertible affine image of the parabola is similar to it

Start with p(s) = (s, s²). An invertible affine map A sends this curve to
q(t) = C + tU + t²V, where U and V are the two columns of its linear
part and C is its translation. The columns are independent, so V is
nonzero.

## Find the similarity

Write V = (b, d) and R = (d, −b). The vectors R and V are perpendicular
and have the same length. The key is to match those two directions,
rather than try to keep the original graph fixed.

1. Shift the curve parameter by k = −(U · V)/(2|V|²). Then the new linear
   vector U + 2kV is perpendicular to V.
2. Let h = det(U,V)/|V|². Since A is invertible, h is nonzero, and
   U + 2kV = hR.
3. Substitute t = k + hs. The curve becomes
   q(k + hs) = q(k) + h²(sR + s²V).
   The map G(x,y) = q(k) + h²(xR + yV) is a plane similarity: its
   two linear columns are perpendicular and have equal nonzero length.

Thus G(p(s)) = A(p(k + hs)). Since every t has the unique preimage
s = (t − k)/h, this recovers the entire affine image, not just a subset
or an example with a particular choice of parameters.

[AffineParabola.lean](AffineParabola.lean) checks this identity, the
positive common squared-distance scale, and equality of the image sets.
This proves the motivating example in the [original question](https://mathoverflow.net/questions/375339/which-subsets-of-the-plane-are-similar-to-all-their-affine-images).
It is separate from classifying the affine maps that leave the graph
unchanged and does not classify all unbounded sets.

To replay, use the two-file procedure from the
[bounded classification](BOUNDED-CLASSIFICATION.md), substituting
`AffineParabola.lean` for the final file.
