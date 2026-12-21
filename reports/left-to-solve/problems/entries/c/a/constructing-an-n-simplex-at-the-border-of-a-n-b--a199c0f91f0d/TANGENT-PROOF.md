# The tangent lines need not meet

In the [original question](https://mathoverflow.net/questions/477283), start with two points on the unit circle. Taking (A=(1,0)) and (B=(-1,0)) gives a genuine base segment: the points are distinct and hence affinely independent. In Euclidean coordinates the tangent condition at a unit point (p) is (p\cdot(q-p)=0). The resulting side lines are (x=1) and (x=-1). They have no common point, so there is no third vertex. In fact, any nonempty intersection of chosen half-planes from those two lines and the base line is unbounded.

The missing intersection is affine: an invertible affine map transports the two lines and cannot make them meet. The unit circle and the Euclidean rule selecting its tangents are separate inputs. The proof does not assume that an arbitrary affine map preserves the unit circle.

The author's comment also specifies a **regular** simplex. Even if the tangents meet, that is a separate requirement. The unit points ((1,0)) and ((0,1)) have tangents meeting uniquely at ((1,1)), but the squared side lengths are (2,1,1).

## Lean and the catalog

[TangentSimplex.lean](TangentSimplex.lean) checks the affine independence, unit-circle conditions, failure of concurrence, transport of the obstruction, and the regularity example. Replay with Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`:

```sh
lake env lean --trust=0 -j1 TangentSimplex.lean
```

The [pinned catalog statement](https://github.com/lefttosolve2/open-math-agents/blob/3211839da681b6e2eb741bb15065194e640d95f4/statements/mo-477283.lean) asks for an ordinary simplex with a prescribed set of facet hyperplanes. The [existing catalog refutation](https://github.com/lefttosolve2/open-math-agents/pull/90751/files) uses a three-dimensional example and a facet-incidence contradiction. Our two-dimensional Lean example checks the original poster's concurrence question directly; it is not a new submission to the catalog.
