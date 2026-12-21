# Shape notes from the contributed statements

## Midpoint plus metric data

These three problems use a midpoint or weighted midpoint. They do not share one metric, so the ordinary affine midpoint lemma cannot settle any of them.

| Original question | What moves and what stays fixed | Gap to the actual question |
| --- | --- | --- |
| [Lower bound on intersection volume of two ℓ¹ balls](https://mathoverflow.net/questions/345785) | Translate the centers together in the same normed space. The displacement, radius and norm are fixed; a common shift carries the intersection and its volume. | The [Lean statement](https://lefttosolve.com/p/mo-345785) gives a contained ball of radius R−d/2, not a volume inequality. Turning the containment into a volume lower bound requires the measure and the norm-ball volume. |
| [Acute isosceles partitions of a polygon](https://mathoverflow.net/questions/341474) | The hypotenuse midpoint is affine, but its equal distances to the three vertices and the acute/obtuse split use Euclidean geometry. A general affine map need not preserve either. | The [Lean statement](https://lefttosolve.com/p/mo-341474) handles one right triangle; the original asks about partitioning a whole polygon and the best bound on the number of pieces. |
| [Hyperbolic intercept theorem](https://mathoverflow.net/questions/331957) | Reuse the two weights on the sides of the same Klein-model triangle. The Lorentz factors depend on the points, so this is not a common Euclidean affine combination. | The [Lean statement](https://lefttosolve.com/p/mo-331957) is an angle disjunction for its defined midpoint. Keep the source's hyperbolic distance and ratio question separate until the definitions and conclusion are matched. |

## Fibers versus sections in convex geometry

- [Lift a plane point set to vertices of a neighborly 4-polytope](https://mathoverflow.net/questions/195905): keep the original two coordinates fixed and vary the two unseen coordinates. A lift must give a full-dimensional hull and support every pair as an exposed edge. This is a search inside projection fibers, not a claim that projecting any 4-polytope recovers the missing coordinates. Its oriented-matroid question is separate from the [displayed coordinate target](https://lefttosolve.com/p/mo-195905).
- [Recognize a polyhedral cone from its two-dimensional sections](https://mathoverflow.net/questions/196467): the cone stays fixed and the two-dimensional affine plane varies; the observation is intersection with the plane, not projection onto the plane. Linear changes of coordinates preserve the cone structure and carry the planes and sections along. The [catalog target](https://lefttosolve.com/p/mo-196467) asks for both directions of the section criterion; examples of polyhedral sections alone do not prove the converse.

These are original-statement comparisons, not new Lean proofs or verdicts on the catalog submissions.
