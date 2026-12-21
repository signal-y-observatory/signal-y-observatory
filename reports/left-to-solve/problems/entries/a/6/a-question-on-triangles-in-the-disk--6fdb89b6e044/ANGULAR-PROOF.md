# Angular ratio in a triangle in the disk

**Original question:** [MathOverflow](https://mathoverflow.net/questions/344268/a-question-on-triangles-in-the-disk). It asks for the angular inequality, not the chord-distance inequality in the listed Lean result.

**Status:** Paper argument below. The angular result has not yet been checked in Lean. No claim of priority or external acceptance.

Let z₁,z₂ have nonnegative real parts and norms strictly below 1. Write θ for the principal argument, with argument zero at the origin. For z in the triangle with vertices 1,z₁,z₂, other than 1 itself, the claimed bound is

`|arg z| / (1 − |z|) ≤ maxᵢ |arg zᵢ| / (1 − |zᵢ|).`

## Argument

Call the maximum K. If K is zero, both endpoints are real nonnegative, and so is every point of the triangle. Suppose K > 0. Put c = 1/K and consider the right-half-plane region with `|arg z| ≤ K(1 − |z|)`, including 0 and 1. In its upper half the non-axis boundary is

`(X(θ),Y(θ)) = (r cos θ, r sin θ),    r = 1 − cθ,    0 ≤ θ ≤ min(K,π/2).`

The curve has X decreasing from 1 to 0, with `X'(θ) = −c cos θ − r sin θ < 0` in the interior. At each 0 < x < 1, the upper points of the region have angle between 0 and the unique θ with X(θ)=x: the defining bound is exactly `x ≤ X(θ)`, while `y = x tan θ` increases with θ. Thus the region at that x is bounded above by the graph f defined by `f(X(θ))=Y(θ)`. At the endpoints x=0 and x=1 the same description follows directly from the bound: x=0 has maximal height `max(0,1−cπ/2)`, and x=1 has height 0.

Differentiation gives `X'Y'' − Y'X'' = r²+2c² > 0`. Hence `f'' = (X'Y'' − Y'X'')/(X')³ < 0` on (0,1). The continuous extension of f is concave. Reflection in the real axis gives the lower graph −f, so `{(x,y): 0 ≤ x ≤ 1, −f(x) ≤ y ≤ f(x)}` is convex.

Both endpoints and 1 are in this region. Their convex hull is therefore in it. Any point in that hull other than 1 has norm below 1 by the triangle inequality and the strict norm bounds at z₁ and z₂, so division by `1 − |z|` gives the stated inequality.

## Lean checkpoint

State the angular bound using the principal argument and an explicit apex exclusion. Check the polar slice and the concavity argument, including the cases K=0 and the two endpoints. The existing chord-distance proof does not discharge this statement.
