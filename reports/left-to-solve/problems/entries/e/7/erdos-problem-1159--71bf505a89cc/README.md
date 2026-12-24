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

## Open the affine chart

Choose an original projective line L∞. Write A for the members of S off L∞, and D for the selected points on L∞. They are disjoint and rejoin to exactly S. For each direction point d on L∞, the parallel class consists of the original lines through d other than L∞.

[BlockingAffineChart.lean](BlockingAffineChart.lean) checks that each line l in this class has the exact original intersection count

    x_l = |A∩l| + δ_d,   δ_d = 1 if d∈D and 0 otherwise.

The incidence witness is the unique meeting point of l and L∞. The chart conditions are equivalent to the original projective conditions: L∞ itself contributes |D|, which must lie in [1,C]. For each parallel class, if d∉D, every affine line must meet A between 1 and C times; if d∈D, the affine range is 0 through C−1.

There are q affine lines in each parallel class. A point off L∞ belongs to exactly one of those lines, by its unique join with d. Thus every direction counts the same original A exactly once. In particular,

    q(1−δ_d) ≤ |A| ≤ q(C−δ_d).

The correction at infinity consumes one slot on every line in its direction, not just a single line. These checks use the original point-degree, unique-join and unique-meeting hypotheses, without a field coordinate model. Ten declarations passed Lean 4.33.1 at trust level zero with standard axioms.

## Test a translated graph in characteristic two

In the affine chart of a field plane, take the points (x,x²+t) for a fixed offset t. This is a specific graph construction over a finite field F of characteristic two; distinct offsets give disjoint graphs. A line of slope a reads the intercept

    y−ax = R_a(x)+t,    R_a(x)=x²−ax.

[BlockingParabolaFibers.lean](BlockingParabolaFibers.lean) connects this equation to the original point coordinates. It proves additivity of R_a and the exact collision rule

    R_a(x)=R_a(y)  iff  x=y or x=y+a.

Slope zero is a bijective reading, so every intercept is covered. At each nonzero slope, an occupied intercept has exactly two original addresses, separated by a. Consequently each translated graph covers exactly half of the q intercepts. This is an exact membership and fiber count, not a bound on an arbitrary curve.

For two distinct offsets t,u, the two half-images are identical when u−t lies in the image of R_a, and disjoint when it does not. They cover every intercept exactly in the disjoint case. Since the original graphs are disjoint, in the identical case the occupied lines receive four affine points and half the lines receive zero; in the disjoint case every affine line receives two. The chart's direction bit therefore matters in the former case.

For a≠0 the scale identity R_a(ax)=a²R_1(x) recovers the original witness in both directions: an offset difference belongs to the image of R_a exactly when its scaled difference (u−t)/a² belongs to the image of R_1. Thirteen declarations passed Lean 4.33.1 at trust level zero with standard axioms.

## Count missed directions for a fixed translate family

Let T be the finite set of offsets, k=|T|≥1, and choose one offset t₀∈T. Write H for the half-field image of R₁. At any nonzero slope a, encode the scaled offset differences by a membership bit in H. If every bit agrees with the anchor, all the translated graphs cover the same half of the intercepts and the direction is missed. If one difference lies outside H, the pair of translates covers every intercept.

[BlockingTranslateBudget.lean](BlockingTranslateBudget.lean) counts these directions without assuming independence of the k−1 membership tests. For a parameter b, the code records whether b(t−t₀) belongs to H for every t≠t₀. The common kernel K consists of those parameters whose every reading lies in H. Equality of two full codes implies their difference is in K, with the original two parameters retained. Each code fiber injects into K by subtracting one original member. Consequently

    q ≤ |K| · 2^(k−1).

The reciprocal-square map a ↦ 1/a² is a permutation of the nonzero field elements. Lean checks that it bijectively recovers the missed slopes from K with zero removed, so the number of missed slopes is exactly |K|−1.

Each missed slope must be selected at infinity, and |D|≤C. Each vertical line contains exactly k points of the actual graph family, so k≤C. The original coverage and cap therefore force

    q ≤ (C+1) · 2^(C−1).

Twelve declarations passed Lean 4.33.1 at trust level zero with standard axioms. The ceiling excludes a uniform cap for a family consisting only of vertical translates of this one parabola as the characteristic-two field grows. It is not an obstruction to all graph families, all blocking sets, or the original conjecture.

## A cap-six construction over characteristic two

Instead of translating a single parabola, use three graphs

    y=cx²,    y=dx²,    y=(c+d)x²,

with c,d,c+d nonzero. In a field of characteristic two with more than two elements, choose c=1 and d different from 0 and 1.

For a nonzero slope a, the graph with coefficient e has the reading e x²−ax. Substitute x=(a/e)u to recover

    e x²−ax = (a²/e) R₁(u).

Thus intercept b is reached exactly when e b/a² lies in the same half-field H used above. If the first two coefficient readings both lie outside H, their difference lies inside H by the checked two-coset rule. In characteristic two this difference is their sum, exactly the reading for c+d. Every intercept therefore has an original graph witness. The zero slope is covered by each individual graph because squaring is bijective.

[BlockingThreeParabolas.lean](BlockingThreeParabolas.lean) checks the actual union of graph points, not a sum of counts that could confuse coincident points. Each graph meets a vertical line once and a finite-slope line at most twice. The union covers every finite-slope line with 1–6 points and every vertical line with at most three.

Complete the chart by adding just the vertical point at infinity. It meets the infinity line once, supplies one point to every vertical line, and leaves all finite-slope counts unchanged. Lean checks all three line types, so the original coordinate line counts lie between one and six. The two-element field is handled separately by selecting a complete vertical line.

The standard homogeneous coordinates behind the checked chart are affine points [x:y:1], finite direction points [1:a:0] and the vertical point [0:1:0]. Lines are respectively z=0, x=kz and y=ax+bz. These are all lines of the ordinary projective field plane. The checked theorem uses this explicit coordinate representation rather than claiming a correspondence with every abstract projective-plane structure.

**Result:** all finite characteristic-two field planes admit cap six in this model. Eighteen declarations passed Lean 4.33.1 at trust level zero with standard axioms, including the coverage, all three projective line counts and finite-field existence. This is a verified bounded family, not a solution for arbitrary finite projective planes or a claim of novelty.

## The odd-characteristic test

For nonzero coefficient e in a field of odd characteristic, completion of the square gives an exact reversible witness:

    e x²−ax=b  iff  (2ex−a)²=a²+4eb.

The reading has reflected fibers x and a/e−x instead of the characteristic-two additive pair. If those two addresses coincide, the fiber has one point; otherwise it has two. [BlockingOddParabolas.lean](BlockingOddParabolas.lean) checks the equivalence and exact fiber cardinalities. The characteristic-two two-coset argument does not follow from this reflected-square structure.

For the same three coefficients c,d,c+d, the nonzero slope a is a rescaling of slope one: reading at x=au is a² times the slope-one reading at u. Normalize c to one by multiplying source addresses and readings by c. The normalized coefficients are 1,d/c,1+d/c.

**Exact obstruction at order 13.** The eleven possible nonzero ratios other than −1 in F₁₃ all miss at least one intercept at slope one. Lean checks this finite statement by kernel reduction, not by an assumed character-sum bound or a search output. The original coefficient normalization and slope scaling then recover an actual missed intercept at every nonzero finite slope, for every original choice of c,d,c+d nonzero. Thus twelve directions need points at infinity. Any cap-six chart has at most six selected infinity points, so some original line is uncovered.

Twelve declarations passed Lean 4.33.1 at trust level zero with standard axioms. This rules out the particular coefficient relation c,d,c+d at order 13; it does not rule out arbitrary leading coefficients, other curves or blocking sets in odd characteristic. The checked characteristic-two cap-six construction remains valid.

## Arbitrary triples of leading coefficients

Dropping the coefficient-sum restriction changes the answer at order 13. [BlockingUnrestrictedTriples.lean](BlockingUnrestrictedTriples.lean) checks the coefficients 1,2,5: their readings cover all intercepts at slopes zero and one in F₁₃. Scaling recovers every nonzero slope from slope one, so the actual union of the three graphs covers every finite-slope line. The reflected-fiber count bounds each graph's contribution by two; every vertical line contains at most three graph points. Add the vertical point at infinity to obtain an actual cap-six point set in the order-13 projective field chart.

At order 19 the unrestricted triple fails. Normalize the first nonzero coefficient to one as before. The kernel checks all 18² ordered pairs of nonzero normalized coefficients, including repeated coefficients. Every triple misses an intercept at slope one. The exact reciprocal coordinate transformation and nonzero slope scale then recover a missed line in all eighteen nonzero directions for every original triple. With at most six points at infinity, some line remains uncovered.

Nineteen declarations passed Lean 4.33.1 at trust level zero with standard axioms. This shows that pure quadratic graphs with just three nonzero leading coefficients cannot provide cap six for every odd-characteristic field. It does not rule out more varied graphs, larger bounded-cap families or other blocking sets. The order-13 success is not a uniform result.

## Structural obstruction in growing odd fields

Let T be any set of k nonzero leading coefficients in an odd finite field of order q. The original slope-one reading for coefficient c misses b exactly when the discriminant 1+4cb is a nonsquare. Let χ be the quadratic character, equal to 0 at zero. [BlockingOddStructural.lean](BlockingOddStructural.lean) checks the exact original reading equivalence, the distinct roots −1/(4c), and the weight

    W(b) = ∏(c∈T) [1−χ(1+4cb)].

Expanding the product keeps every subset of T exactly once. The empty subset contributes q to Σ_b W(b). A nonempty subset U gives a signed multiplicative character sum of the polynomial ∏(c∈U)(1+4cb). Its roots are distinct because the coefficients are distinct and nonzero. It is not a scalar times a square, so the classical [Weil character-sum estimate (Theorem 2.4)](https://web.williams.edu/Mathematics/sjmiller/public_html/math/papers/Diophantine_m_tuples_in_finite_fields10.pdf#page=6) bounds its absolute value by (|U|−1)√q. The Lean proof uses the weaker |U|√q as an explicit numerical hypothesis; it does not reprove Weil's theorem.

Outside the at most k zero-discriminant intercepts, weight is 2^k exactly for a missed intercept and zero otherwise. At an exceptional root it is at most 2^k. Summing the checked expansion and these bounds gives a coarse but sufficient lower bound for the number N of genuinely missed intercepts:

    N ≥ q/2^k − k(√q+1).

A cap C forces k≤C, because the vertical line x=1 meets every distinct graph at a distinct original point. If q>[2^(C+1)(C+1)]², the lower bound is positive and q−1>C. Lean checks the threshold inequality, lifts the missed intercept to every nonzero slope, and recovers that at least one original affine line has neither a graph point nor a selected direction point at infinity.

Eighteen declarations passed Lean 4.33.1 at trust level zero with standard axioms. Together with the cited Weil estimate, this excludes a uniform cap for **any bounded family of pure quadratic graphs y=cx² with distinct nonzero c** as the odd field grows. The finite examples are therefore instances of a structural obstruction, not a reason to enumerate more primes.

## Current boundary

The characteristic-two field-chart cap-six construction is checked. The odd-field pure-quadratic route is excluded for a uniform cap by the stated character-sum bound. This does not exclude other curves, other blocking sets or non-Desarguesian planes; Erdős 1159 remains open. Retain the original obligation rather than treating the excluded family as a negative solution.

Nothing submitted to Left to Solve.
