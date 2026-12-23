# Ben Green's Open Problem 50

## Original question

Let A be a nonempty subset of F₂ⁿ of density α. Does its tenfold sumset 10A contain a translate of a subspace of codimension at most C log₂(1/α), for a single absolute constant C?

[Original source](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#section.6) · [Catalog](https://lefttosolve.com/p/Green50.green_50) · [Pinned Lean statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/GreensOpenProblems/50.lean#L54)

The ten summands may repeat. The polynomial Bogolyubov question is distinct from polynomial Freiman–Ruzsa; the source notes that the latter does not settle this problem.

## Affine shape

A flat is v + W, where W is its direction subspace. The anchor v may move; codimension and the directions of W are preserved by invertible affine coordinate changes. Over F₂ a pair of points in this flat has sum equal to its difference in W, because v + v = 0.

## Current checkpoint

[Green50DenseFlat.lean](Green50DenseFlat.lean) proves that if B comprises more than half of the points of W, and v + B is contained in 5A, every r in W has two witnessed points of v + B summing to r. For each r, B and r + B must intersect by the cardinality bound. The original two endpoints are retained, so r belongs to 10A. The entire W is recovered, not merely a projected image. Lean also checks that when A itself has density greater than one half, 2A already fills the ambient space.

Six declarations passed Lean 4.33.1 at trust level zero with only standard axioms. These are sufficient conditions, not a proof of the unrestricted logarithmic codimension bound.

## Next checkpoint

Find a flat of logarithmically bounded codimension with more than half of its points in 5A, or another construction that recovers a flat in 10A directly. Keep that codimension target tied to the original density α; a larger sumset or a weaker dimension bound does not settle the conjecture.

[Related affine shapes](../../../../../affine-audit/SHAPE-NOTES.md). Nothing submitted to Left to Solve.
