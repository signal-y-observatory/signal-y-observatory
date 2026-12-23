# Erdős Problem 1159

## Original question

Does there exist one absolute constant C>1 such that, in every finite projective plane, some point set S meets every line in at least one and at most C points?

[Original source](https://www.erdosproblems.com/1159) · [Erdős (1981), original question](https://www.renyi.hu/~p_erdos/1981-16.pdf) · [Catalog](https://lefttosolve.com/p/Erdos1159.erdos_1159) · [Pinned Lean statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/1159.lean#L43).

The bound must hold independently of the plane and its order. Erdős, Silverman and Stein's [1983 paper](https://www.maths.tcd.ie/EMIS/classics/Erdos/cit/pdf/52105004.pdf) gives a logarithmic upper bound; a logarithm of the order is not an absolute constant.

## Affine shape

Choose points, then read their intersections with each original line. A projective incidence-preserving coordinate change carries the same exact set and line intersections. Pairwise recovery uses the unique line through distinct points. Do not confuse this with constructing a projective plane or assuming every plane comes from a field.

The existing [finite incidence construction](../../../../../finite-incidence/README.md) and [order-10 incidence proof](../../../../../erdos-723/Order10RowCombinations.lean) supply the same pair-recovery pattern. Here the carrier is arbitrary order q, and the target is coverage with bounded multiplicity, not plane existence.

## Current checkpoint

For a plane of order q let s=|S|, N=q²+q+1, and x_l=|S∩l|. Each selected point belongs to q+1 lines. Each distinct pair belongs to exactly one line. [BlockingIncidence.lean](BlockingIncidence.lean) recovers the exact first and second moments:

    Σ_l x_l = (q+1)s,
    Σ_l x_l² = s(q+s).

The second moment retains the diagonal pair at its full point degree and every distinct pair at its unique line. It is calculated directly from the original Boolean incidence and selected finite set. Lean takes the usual plane line-count, point-degree and unique-join properties as explicit hypotheses.

If every line has 1≤x_l≤C, then (x_l−1)(C−x_l)≥0. Adding these inequalities gives the necessary bound

    s² − (C(q+1)+1)s + C(q²+q+1) ≤ 0.

For q≥5, C=3 makes this impossible. Completing the square leaves a strictly positive term, 3q²−12q−4. Thus every line-hitting set in such a plane meets some line in at least four points. This is a necessary condition, not a new claim to solve the open problem.

At cap four, completing the square gives

    (2s−4q−5)² ≤ 24q+9.

A cap-four candidate must therefore have size 2q+O(√q). The inequality does not establish any such candidate exists.

Eight declarations passed Lean 4.33.1 at trust level zero with standard axioms. The proof is for arbitrary finite incidence with the explicit plane hypotheses, not a proof of the unrestricted existential target.

## Next checkpoint

Choose an affine chart by removing one line. Recover each parallel class from its point on that line; separate the selected points at infinity from the selected affine points. Match the coverage and cap in every direction without changing the original projective-plane obligation. No result for only one field family settles all planes.

Nothing submitted to Left to Solve.
