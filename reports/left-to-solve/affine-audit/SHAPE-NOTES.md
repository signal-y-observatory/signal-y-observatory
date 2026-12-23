# Shape notes from the statement audit

## Binary sumsets containing a translated subspace

All three questions look for a coset of a large subspace in a sumset. A shift changes the anchor of a coset, not its direction or dimension; an invertible linear coordinate change carries both the sumset and the subspace. Shifting A by u shifts mA by m·u, so the statement must keep track of the number of summands. The current goals differ in what they assume and which sumset they bound.

| Original question | Hypothesis and target | What can be reused |
| --- | --- | --- |
| [Dense set, ten summands](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/GreensOpenProblems/50.lean#L54) | A nonempty subset of the binary vector space has density α; find a coset in 10A of codimension at most a constant times log₂(1/α). | The coset and dimension language. The ten-summand result would not give a two-summand result. |
| [Small additive complement, two summands](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/GreensOpenProblems/52.lean#L39) | A plus some set of K translations covers the space; find a coset in 2A whose codimension is bounded only by K. | Keep the stronger logarithmic-in-K form and its known counterexample under this question. Refuting the logarithmic estimate does not refute every bound depending only on K. |
| [Partition into K parts, two summands](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/GreensOpenProblems/53.lean#L40) | The whole space is partitioned into K pieces; find one piece whose doubled sumset contains a coset with codimension bounded only by K. | The same target shape. A partition is not evidence that a part has a small additive complement. |

The [Green 50 checkpoint](../problems/entries/b/1/ben-green-s-open-problem-50--14ea37abe77b/README.md) now checks dense-fiber recovery, quotient codimension, doubled Hamming-ball obstruction, the exact period-space quotient, the conditional high-density bound from Kneser growth, and even-sum transport of a dense local slice with exact ambient codimension. The exact information-set projection bounds every affine slice of the Hamming family; the binomial second-moment estimate excludes universal dense-source-slice existence. The general logarithmic codimension guarantee remains open.

## Finite incidence: meeting every line

[This question](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/1159.lean#L43) starts with a finite projective plane and seeks a subset meeting each line between 1 and C times, for one constant C across all planes. Incidence-preserving changes of coordinates keep the intersection counts. This belongs with incidence, but neither constructs a plane nor determines its order. Keep the goal separate from the [full-plane and Latin-square questions](../finite-incidence/README.md).

[Erdős 1159](../problems/entries/e/7/erdos-problem-1159--71bf505a89cc/README.md) now checks both moments from the point degree and unique line through a distinct pair. Coverage and cap give a quadratic mass inequality; cap three is impossible for q≥5. The next route is parallel-class recovery in an affine chart, not an assertion of universal bounded-cap existence.

## Collinearity plus a metric constraint

[Minimum circles determined by a point set](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/506.lean#L66) excludes both collinear and cospherical configurations and asks for a circle count. An invertible affine map preserves the first condition but can turn circles into ellipses. Record a mixed shape, not a pure affine equivalence; similarities preserve the entire circle-count question. The small-size branch is nested under the same minimum problem.

The other questions retain their separate gates. These notes record the carrier, move, invariant, and original obligation, and identify where a shared shape does not yet justify reusing a proof.
