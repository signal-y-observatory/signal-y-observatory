# An affine characterization of ellipsoids?

## Original question

For a volume-one compact convex body K, reflect it through a variable
boundary point x and take the convex hull of the two bodies:

    H(K,x) = conv(K ∪ (2x − K)).
    f_K(x) = vol(H(K,x)).

Question 1 asks whether constant f_K on the entire boundary implies
that K is an ellipsoid. Question 1a asks whether constant f_K at least
forces central symmetry; Question 1b asks whether the ellipsoid
conclusion holds when central symmetry is assumed. Question 2 asks
whether the greatest possible minimum of f_K is the ellipsoid value
e_n = 1 + 2 σ_(n−1)/σ_n.

- [Original question](https://mathoverflow.net/questions/286244/an-affine-characterization-of-ellipsoids)
- [Catalog statement and evidence](https://lefttosolve.com/p/mo-286244)
- [Pinned Lean statement](https://github.com/lefttosolve2/open-math-agents/blob/3211839da681b6e2eb741bb15065194e640d95f4/statements/mo-286244.lean)
- [Pinned disproof](https://github.com/lefttosolve2/open-math-agents/blob/3211839da681b6e2eb741bb15065194e640d95f4/proofs/mo-286244.lean)

The catalog proposition states the affirmative answer to Question 1
for all n ≥ 1. Its proof file is a disproof of precisely that proposition,
not a proof of the affirmative answer.

## Current result

Questions 1, 1b and 2 are refuted at their original scope by the checked
area-one hexagon. Question 1a is now proved for the planar polygon
case with compact full-dimensional convex hull, distinct cyclic
vertices, actual supporting sides and strictly positive oriented
off-edge determinants (no redundant collinear boundary vertices).
The formal conclusion is central reflection of the entire original
hull, not just agreement of a finite sample. The smooth strictly convex planar case is also reduced in Lean to
the classical halfway-affine-diameter symmetry criterion in every
original support direction. Applying that cited theorem gives central
symmetry under the regular boundary hypothesis; the classical theorem
itself has not been replayed in Lean. General nonsmooth convex bodies
and higher dimensions remain outside the checked scope.

The final checked declaration is
[strict_polygon_constant_symmetric](PolygonAntipodalSupport.lean).
The preceding declarations establish why the original opposite
edge displacements must be equal in magnitude and reversed.
For the regular strictly convex case, the joined declaration is
[smooth_area_midline_criterion](SmoothAffineMidline.lean).

## Affine shape

The boundary point moves with the entire body. For an invertible
affine map A, the reflected point is carried exactly:

    A(2x − y) = 2 A(x) − A(y).
    A(H(K,x)) = H(A(K), A(x)).

The boundary is carried exactly, and volume is multiplied by the
absolute determinant of A's linear part. Thus both the numerator
f_K(x) and the body's own volume transform by the same factor.
This is the original affine shape, without fixing the chart's origin.

## Checked counterexample

The centrally symmetric area-one hexagon

    K = {(u,v) : |3u| ≤ 1, |v| ≤ 1, |3u − v| ≤ 1}

is not an ellipsoid: an actual nontrivial straight boundary segment
rules out strict convexity. For every boundary point x, the reflected
hull is exactly the Minkowski sum K + [0,2x]. The determinant coordinate
p ↦ det(2x,p) has exact image [−2/3,2/3] on K; a determinant-one
(up to sign) linear chart turns the segment addition into an increase
of one in each nonempty fiber. Integrating gives

    f_K(x) = 1 + 4/3 = 7/3

at every boundary point, not just the vertices.

[EllipsoidHexagonReplay.lean](EllipsoidHexagonReplay.lean) independently
replays the catalog's 477-line disproof using the exact definitions,
proposition and proof body. Original statement blob
e7557386b6533aff0a24bfe9df38152eb39cc5f4 and proof blob
b093e45ffcc59928a512493afa9b6803d659cf93.
Lean 4.33.1 trust zero, single thread, exit 0; two original deprecation
warnings about EuclideanSpace single-coordinate lemmas; only standard
axioms. Existing source credited and archived with its
[Apache-2.0 license](LICENSE-APACHE-2.0) and
[attribution](NOTICE-LEFT-TO-SOLVE.md).

[EllipsoidHexagonJoin.lean](EllipsoidHexagonJoin.lean) adds thirteen
independently checked endpoints. The reflection, hull, volume and
frontier transport are exact. The symmetric counterexample directly
refutes Question 1b as well as Question 1. The boundary is nonempty,
and its entire set of f-values is the singleton {7/3}; hence the
minimum really is 7/3. Since π > 3, the posted two-dimensional
ellipsoid value 1 + 4/π is strictly smaller:

    1 + 4/π < 7/3.

This refutes the universal upper bound in Question 2 already in
dimension two, including within the centrally symmetric subclass.
No numerical approximation to π or finite boundary sampling is used.
Question 1a remains separate: the hexagon is centrally symmetric,
so it gives no counterexample to that implication.

Both files completed at trust zero with standard axioms only;
the joined source has no warnings.

| File | SHA-256 source | SHA-256 check log |
| --- | --- | --- |
| EllipsoidHexagonReplay.lean | `0f538b6a18778bcb426c9f2eed1cbc62dc907d7d1dd18b4a87d2894df77e1395` | `989d377eb61e65d30b2570f2243836a83003d64da5663fa7ef2acc75198c65f6` |
| EllipsoidHexagonJoin.lean | `63f2e0234450a85d60de560a733a6fa9558805a40eb95ca8a46f1f8a1a4a7538` | `79cd20c822988ec2e1374cfea2a12682edcce44c312189f3a6955c646b1edd39` |

Reproduce with Mathlib v4.33.1 and Lean `--trust=0 -j1 --root=.`.
Build the replay with `-o EllipsoidHexagonReplay.olean`, then the
joined source with this directory on LEAN_PATH.

## Question 1a: the directional symmetry criterion

Write h_K(l) for the maximum of a continuous linear functional l
over the original compact body. It is attained at an original point.
Center the reflected hull at its moving point x:

    C(K,x) = conv((K−x) ∪ (x−K)).

This is exactly H(K,x)−x and has the same volume. Its support is

    h_C(l) = max(h_K(l)−l(x), h_K(−l)+l(x))
           = (h_K(l)+h_K(−l))/2
             + |(h_K(l)−h_K(−l))/2 − l(x)|.

The half-width is fixed; the absolute imbalance changes with x.
The maximum always comes from one of two actual original extreme
points. For each direction separately, the midpoint of its two
opposite extreme witnesses is inside K and attains the half-width.
But the direction-dependent choices of midpoint need not agree.

[ReflectedHullSupport.lean](ReflectedHullSupport.lean) verifies that
a single common point c simultaneously attaining the half-width in
every direction is equivalent to central symmetry of the **original**
body. The proof recovers exact membership from its support inequalities
by convex separation. In a finite Euclidean chart, the coordinate
interval midpoints determine the only possible common center. All
other directions remain tests of that same candidate.

This criterion does not turn constant *volume* into constant
directional supports. In the already checked area-one hexagon,
the actual boundary points x=(1/3,0) and y=(0,1) both give volume 7/3.
The horizontal supports of their centered reflected hulls are,
respectively, 2/3 and 1/3. Both support values are checked, not sampled.
Thus equal scalar volume does not imply equality of the reflected
shapes or of their support readings. A proof of Question 1a must use
a further argument linking the entire boundary volume function to the
shared directional balance.

Twenty theorem endpoints independently checked at Lean 4.33.1 trust
zero, single thread, exit 0, no warnings; only standard axioms.
Source SHA-256 `f360d7f20da221fcd86b292d118f5982b07db295270f42f8e480ab21d170d6d0`;
log SHA-256 `ff7fed5d2ca8c1e88eda10e5e05e4ddf83e6b5f768f0b82a98608e5356fee527`.
Compile after the earlier replay and joined module.

## Exact triangle edge map

Use coordinates (height, horizontal). The standard triangle is
T = {(y,u) : y ≥ 0, u ≥ 0, y+u ≤ 1}, with actual moving point
x=(0,t) on its base for 0 ≤ t ≤ 1.

Set a=min(0,2t−1), b=max(1,2t). The endpoints satisfy a+b=2t and
b−a=1+|2t−1|>0. The convex hull of the original triangle and its
reflection through x is exactly the parallelogram with corners
(1,0), (0,b), (−1,2t), (0,a). The coordinates are the original top
and its reflection and the two extreme original/reflected base sites.
One chart works for the whole line of anchors:

    (r,s) ∈ [0,1]² ↦ (r−s, a−ar+bs).

Every original point has an exact recovered square address. Reflection
replaces (r,s) by (1−r,1−s), and all four chart corners have actual
original or reflected witnesses. Convexity then proves equality of
the hull with this whole chart, not just containment. The chart
determinant has absolute value b−a, so the unnormalized hull area is
1+|2t−1| for every t (including beyond the edge).

At t=1/2 the hull partitions into the two original triangles meeting
only on their horizontal base, which has area zero. The hull area is
one, reflection preserves area, and each triangle has area 1/2.
Coordinate transport to EuclideanSpace preserves the actual sets and
Lebesgue measure. For every volume-one invertible affine image of the
standard triangle the exact boundary formula is therefore

    f_K(x(t)) = 2 + 2|2t−1|,  0 ≤ t ≤ 1.

It takes value 4 at both vertices of this edge and value 2 at its
midpoint; the vertices alone would falsely suggest constancy.
Every such triangle fails the hypothesis of Question 1a. This is a
verified exclusion of this family, not proof of central symmetry
for all bodies.

[TriangleReflectedHull.lean](TriangleReflectedHull.lean) checks 18
theorem endpoints: original and reflected membership, chart
complement, four corner recovery, exact convex hull and determinant
area. [TriangleReflectedVolume.lean](TriangleReflectedVolume.lean)
checks 14 further endpoints: the zero-overlap midpoint partition,
volume normalization, Euclidean measure transport, boundary witnesses
and nonconstancy in every invertible volume-one affine chart.
Both completed in Lean 4.33.1 trust zero, single thread, exit 0, no
warnings; only standard axioms. The earlier replay and join were also
rebuilt.

| File | SHA-256 source | SHA-256 check log |
| --- | --- | --- |
| TriangleReflectedHull.lean | `04fa1cf479ae061bb85594813cc919085b4ac5d947bbb011b9cb02dcdb111f01` | `2bc6012846dfb1bbc474f3a54307d5b2a7dfdcf2f66d1a8422a641a4150ec8a4` |
| TriangleReflectedVolume.lean | `d562adf5b3303e7ac36872b6bd49ee8660992923cd679d932f9ebd19cff03722` | `e2b6acdc77444d91ce36537352a5f31e2dbd47a0876f62217ff5c6fea7abec23` |

Compile the reflected-hull chart after the earlier hexagon join,
then compile the reflected-volume source with all modules on LEAN_PATH.

## Finite event map for any planar polygon edge

Let the original polygon have n labeled vertices v_i. Along an edge,
x(t)=x_0+t d for 0≤t≤1. Keep both copies of every label: v_i is fixed,
and the reflected point 2x(t)−v_i translates with velocity 2d. Thus
every labeled point has the form a_i+w_i t D, where D=2d and w_i is
0 or 1. The same direction applies to every moving difference.

For any three labels, the orientation determinant is affine in t:
the coefficient of t² is a determinant of parallel velocities and
vanishes. For any two labels, each coordinate difference is affine
as well. Include the roots of all these linear expressions, together
with 0 and 1, in a finite event set. Constant expressions cannot
change sign, so their formal roots can be included harmlessly.
There are at most 2+(2n)³+2(2n)² candidate events; duplicates and roots
outside the edge need not be visited.

Between any consecutive events, the signs and zeros of every
orientation and coordinate difference are unchanged. In particular,
the full set of directed supporting pairs is unchanged, and the
equalities of labeled points are unchanged. This also retains the
ordering information for points collinear along a supporting edge.

For any fixed ordered list of edges, the doubled signed shoelace
sum is affine in t. Its value at an intermediate parameter is exactly
the linear interpolation of the endpoint values. Only after checking
that the ordered list is the actual convex hull boundary can this
be identified with its area. No area theorem for arbitrary edge lists
or universal central-symmetry claim is assumed.

[PolygonReflectedEvents.lean](PolygonReflectedEvents.lean) checks 18
endpoints, including the actual fixed and reflected copies, determinant
and coordinate formulas, event bound, sign and collision preservation,
supporting pairs and interpolation. Lean 4.33.1, trust zero, single
thread, exit 0, no warnings; only standard axioms.

| File | SHA-256 source | SHA-256 check log |
| --- | --- | --- |
| PolygonReflectedEvents.lean | `a6c173c42d6327a907928660100e8ea28596984426b845d8ae73ba1a68a70503` | `cae66696675cc681bc9e7cddbc99b2461f9eca4a7fb9fd1fba396a592578d051` |

## Recovering the exact hull faces and their cyclic order

A supporting pair alone can describe only part of a straight boundary
edge, or even two coincident labeled points. To recover a maximal face,
first require distinct endpoints A and B, then require every vertex to
lie on the left side of the directed line AB. Every vertex on that
line must have both coordinates between those of A and B.

The last test is exactly membership in the segment AB: one nonzero
coordinate displacement recovers the interpolation parameter, and
the zero orientation recovers the other coordinate. The entire
convex hull intersected with the supporting line equals that closed
segment. This follows because the nonnegative orientation condition,
with zero orientation restricted to the segment, is convex. The
reverse inclusion follows from convexity of the hull and the two
original endpoint witnesses. Conversely, if the supporting face
is exactly that segment, every collinear labeled vertex satisfies
the coordinate test.

All three tests are invariant between events (distinctness, support,
and coordinate order on the zero orientations). Thus the entire
directed maximal-face graph stays fixed, including duplicate labels
representing the same geometric point. A complete cyclic certificate
uses one label per distinct geometric vertex, the usual cyclic next
position, all adjacent maximal faces, and every other admitted labeled
edge represented by one of those faces. If such a certificate is
admitted at one parameter, the same representative labels in the same
cyclic order remain admitted throughout the event interval.

[PolygonBoundaryRecovery.lean](PolygonBoundaryRecovery.lean) checks
16 endpoints in Lean 4.33.1 at trust zero, single thread, exit 0,
no warnings; only standard axioms.

| File | SHA-256 source | SHA-256 check log |
| --- | --- | --- |
| PolygonBoundaryRecovery.lean | `3381d3762eeac702338b1ed03e9a8ef1ed050b90d3e3b4075f2bf98fe3ffeab9` | `1929f0c336ae24ee34d0e7ec286d4e61494438619a00313cfa9e0e94ed205c82` |

Compile after PolygonReflectedEvents.lean with the earlier module
on LEAN_PATH. The complete-cycle result transports an existing
certificate; it does not assert existence for every arbitrary
point cloud. The actual Lebesgue-area correspondence still requires
the geometric triangulation and measure-additivity argument.

## Exact fan area from a certified frontier

Translate the interior center to zero. For any nonzero point x of
the compact hull, the nonnegative ray parameters t satisfying
t x ∈ K form a closed bounded set containing 1. Its greatest member
recovers an actual frontier point: an interior ball would permit a
larger parameter. Convexity and the interior center also give
uniqueness of the frontier point along each ray.

Given a cover of the frontier by the actual edge segments, each
hull point is therefore in one of the corresponding triangles from
the center, and each triangle lies in the hull. This proves exact
union, not just a cover of the labeled sites.

The triangle over edge A,B has exact coordinates aA+bB,
a,b≥0 and a+b≤1. Its linear chart is the original standard triangle
with columns A,B, hence its Lebesgue area is |det(A,B)|/2, including
the singular case. If two frontier segments meet only at a single
vertex (or not at all), radial uniqueness forces their triangles to
overlap only on the radial segment to that vertex. The latter has
zero determinant and zero area. Finite measure addition then gives
the actual hull area as the sum of the triangle areas.

For an oriented cycle with nonnegative determinants and cyclic
permutation σ, the total is

    area = (1/2) Σ_i det(v_i, v_{σ(i)}).

The common center cancels: det(v_i−c,v_{σ(i)}−c) differs from the
original determinant by det(c,v_i)−det(c,v_{σ(i)}), and the two
sums agree by permutation. The formula is proved for Lebesgue
measure, not assumed as a definition of area.

[PolygonFanArea.lean](PolygonFanArea.lean) checks 16 endpoints in
Lean 4.33.1, trust zero, single thread, exit 0, no warnings; only
standard axioms. It imports the original triangle volume and
boundary recovery. Its frontier coverage, singleton intersections,
interior center and orientation are explicit geometric hypotheses;
the existence of a complete face cycle and automatic discharge of
these hypotheses for every polygon have not yet been verified.

| File | SHA-256 source | SHA-256 check log |
| --- | --- | --- |
| PolygonFanArea.lean | `86cb9f449a1d59c13476a2790dc7ec6fb8f18fe24cb998ef02e65cb1169234fb` | `6f578afc9d1093e4892dc27e53f73c7f6a5b98a5755b28fd3bbba813b034660c` |

## From finite supporting sides to the entire frontier

For each directed edge with distinct endpoints A,B use the affine
side reading det(B−A,x−A). The intersection of the nonnegative
halfplanes is closed and convex. Its strict-inequality region is
open because there are finitely many sides. A point of the frontier
must therefore have an active (zero) side. Conversely, a zero on
a genuine side cannot be interior: a small displacement in its
outward perpendicular direction gives a negative reading. This
also proves that strict side inequalities characterize interior
membership exactly.

When every active side intersection is the exact maximal edge
segment, the entire frontier equals the union of those segments.
Two different maximal segments intersect at most in one point:
if either endpoint has a strictly positive reading for the other
side, a convex combination lying on that side must have zero
weight at that endpoint. If all four cross-readings are zero,
each segment is contained in the other, contradicting their
distinctness. This handles adjacent and nonadjacent edges without
assuming pairwise disjoint labels.

An interior center has strictly positive determinant readings.
The frontier and overlap conditions of the fan area theorem are
now consequences of the finite halfspace/face certificate.
For the original finite vertex hull, containment in the supporting
halfplanes follows directly from the original vertex tests and
convexity. Its compactness follows from finiteness. The reverse
inclusion (halfplane intersection contained in the original hull)
remains explicit; it must not be silently substituted for the
original point-set membership.

[PolygonFrontierCertificate.lean](PolygonFrontierCertificate.lean)
checks 21 endpoints, including the exact original-hull area join
under that reverse membership certificate. Lean 4.33.1, trust zero,
single thread, exit 0, no warnings; only standard axioms.

| File | SHA-256 source | SHA-256 check log |
| --- | --- | --- |
| PolygonFrontierCertificate.lean | `a2a584881280bbb3b7d6c2b7786b3d05c2a19d94f858ddc9f48777a508e9e20c` | `44dca6d68f989a5fedf44b38f797ce49eaddba94291f43fe1837b04588d8d94b` |

## Exact reverse membership in the original finite hull

For a point x outside the full-dimensional compact hull, strict
separation supplies a linear functional f with f(x) greater than
every original vertex reading. Choose an original maximizing
vertex q. The affine tilt g(z)=±det(x−q,z−q) vanishes at q and x,
so tilting f by τg retains their separating gap. Some original
vertex has positive tilt (the full-dimensional hull cannot lie
in the line qx); choose the sign accordingly.

Among the finitely many positive tilt readings take the minimum
of (f(q)−f(p_i))/g(p_i). This nonnegative parameter gives a first
contact r distinct from q, while every other vertex stays on the
same allowed side. The resulting functional remains strictly
separating at x and constant along qr. In two dimensions its
direction is equivalent to the directed side determinant, with
one of the two orientations chosen by the sign of the exterior
reading. Thus every exterior point violates a genuine supporting
side through two distinct original vertices.

Extend that pair to the two extremal original labels along its
supporting line. A scalar parameter on the original displacement
recovers each collinear point exactly. Its finite extrema contain
every collinear vertex in the closed segment, and the new side
determinant is the old one multiplied by a strictly positive
factor. The exterior violation therefore survives extension to
a maximal face.

Consequently the original convex hull is exactly the intersection
of all maximal supporting halfplanes, not just contained in
them. The prior reverse membership hypothesis can now be removed.
For a finite complete list of distinct maximal faces, the exact
face and interior-center witnesses, original hull membership, and
actual determinant area are all joined in one theorem. Completeness
here means that every admitted maximal supporting pair has its
geometric endpoints represented by the list; duplicates are
not double-counted. The area sum works without assuming a cyclic
order. It remains to transport this finite list across the earlier
event intervals and verify continuity at the events.

[PolygonHullRecovery.lean](PolygonHullRecovery.lean) checks 22
endpoints in Lean 4.33.1, trust zero, single thread, exit 0,
no warnings; only standard axioms.

| File | SHA-256 source | SHA-256 check log |
| --- | --- | --- |
| PolygonHullRecovery.lean | `d414d917f66e6756dc32ccfed047ef7691bee05a2eafd673acd853e31c029f38` | `7ae3403c4bb0f10c21285b26b674fd9dbbb1b152bb14ab8ba2b4d6cd91ed8148` |

## Exact finite area-constancy test on an edge

Identify the ordered pair coordinates with the two-coordinate
Lebesgue carrier; segment membership and determinant readings
are exactly preserved. The earlier orientation and coordinate
tests are identical to the maximal-face tests used for actual
hull area. A complete maximal-face list can be specified at one
interior sample in a gap between consecutive events. Every
listed edge, every geometric endpoint match covering another
admitted pair, and every nonzero cross-orientation distinguishing
two faces is invariant in the gap. Consequently the same list
certifies actual hull area everywhere in that gap.

All vertices move parallel to a common displacement. Each
directed edge determinant is affine in the parameter, so the
sum for the fixed face list is affine. For a hull with the origin
in its interior, all the directed determinants are nonnegative.
The area is therefore the real value of the exact Lebesgue
measure, given by half that affine sum.

There is no need to assume area continuity at an event. Evaluate
the event parameters themselves, and two distinct interior
parameters of every consecutive gap. Equal readings at the two
interior positions force the affine slope to vanish. Equality
at every event and both interior readings for every gap is
necessary and sufficient for constancy on the entire edge.

For a simple unambiguous finite query set, the implementation
includes all event parameters E and the two trisections of all
pairs in E×E; only those within [0,1] are tested. It has at most
|E|+2|E|² candidates. A smaller implementation can use just
adjacent pairs. The event set already includes 0 and 1.

[PolygonEventArea.lean](PolygonEventArea.lean) checks 17 endpoints
in Lean 4.33.1, trust zero, single thread, exit 0, no warnings;
only standard axioms. The entire dependency chain was replayed
in a rebuilt cloud environment. The test has explicit hypotheses
that the centered hull has nonempty interior and that one
complete distinct maximal-face certificate is supplied per
open event interval. The test verifies those lists and their
transport; automatic representative selection and the centered
reflection setup are still separate from the theorem.

| File | SHA-256 source | SHA-256 check log |
| --- | --- | --- |
| PolygonEventArea.lean | `29f9424d5a063591dbb2e8803b31bec2e4370f38a088f760a5e3b1e52e4bb732` | `e18cbf5dcd256294a10387e49e59aa4a00344718d137204c6f501e9bf3f94f5c` |

## Automatic finite face selection

The original labels provide a finite set of ordered pairs.
Filter the list by the exact maximal-edge test, then take its
image under the map to actual ordered geometric endpoint pairs.
This removes repeated labels without changing the represented
geometry. The resulting list has at most m² pairs for m labels.
It is nonempty when the hull has an interior center: compactness
gives an exterior point, and the already proved separation and
maximal-extension results supply an original pair.

To prove that no two remaining pairs represent the same face,
the scalar parameter along a nondegenerate segment identifies
its endpoints uniquely up to reversal. A segment equality
therefore forces the same or reversed actual endpoints. A
reversal of two directed supporting sides would force every
original label onto one line, contradicting the interior.
If all four cross-orientation readings vanish, each maximal
segment contains the other's endpoints, so the segments coincide
and their directed endpoint pairs are equal. Distinct geometric
pairs must therefore have one of the nonzero cross-readings
required by the earlier certificate.

Selecting one original representative from each geometric pair
gives the complete duplicate-free face certificate. It covers
every admitted maximal labeled pair and retains all distinct
faces. The proof uses a finite classical choice of representatives;
for rational input these are explicit finite comparisons.

[PolygonFaceSelection.lean](PolygonFaceSelection.lean) checks 12
endpoints in Lean 4.33.1, trust zero, single thread, exit 0,
no warnings; only standard axioms. The final theorem removes
the supplied face-list premise from the finite constancy test:
for a finite parallel-motion family with zero in the interior
of its original hull throughout [0,1], equality of the finite
sample readings is equivalent to constancy on the whole interval.

| File | SHA-256 source | SHA-256 check log |
| --- | --- | --- |
| PolygonFaceSelection.lean | `274a27aa6ffbc1e85334036f0c45e7215431c6e6b0b20ee5bfa2f4715d1850ea` | `1127beef2d776f8f88e0f0871393dd981b5f90916f0bb0e2552bc8455620fa98` |

## The complete finite test on the original reflected polygon

For an anchor x(t)=x_0+t d, keep every original vertex v_i and
its reflected copy. After translating the anchor to zero, the
two copies are v_i−x(t) and x(t)−v_i. Their velocities are
−d and +d, exactly the parallel-motion model. The finite label
range is precisely the union of the translated original vertex
set and its negative. Convex hull commutes with these affine
operations; the hull of the two label sets is the translation
of the original reflected convex hull, including all original
convex combinations, not a replacement polygon.

The centered reflected hull always has zero in its interior
when the original polygon has nonempty interior. An actual
interior witness of the original polygon gives an interior
point of one translated copy, and its negative gives another
interior point from the reflected copy. Their midpoint is zero
and lies in the interior by convexity. This does not require
the observation anchor itself to be interior to the original
polygon. Translation preserves Lebesgue area. The coordinate
equivalence between the two real coordinates and EuclideanSpace
preserves the original sets and Lebesgue measure, so the finite
test checks the exact real reading of the original f_K(x).

For the entire boundary, translate the original polygon to an
interior origin. The exact maximal-edge filter recovers its
original halfplane intersection. Its frontier equals the union
of all those closed maximal segments; their affine edge
parameters cover every actual boundary point, including shared
vertices. Apply the automatic event test on each of those
finite edges. Equality at all the finitely many tested
parameters is equivalent to equality of f_K at every point
of the original boundary. Comparisons are on the real-valued
area, and the finite hull has finite Lebesgue measure.

[ReflectedPolygonConstancy.lean](ReflectedPolygonConstancy.lean)
checks 27 endpoints in Lean 4.33.1, trust zero, single thread,
exit 0, no warnings, only standard axioms. The whole-boundary
theorem is stated in an interior-origin chart; the edge theorem
works for arbitrary origins with nonempty original interior.
This establishes the exact finite test for full-dimensional
finite planar polygons, not the general conclusion of Question
1a or any assertion for arbitrary convex bodies.

| File | SHA-256 source | SHA-256 check log |
| --- | --- | --- |
| ReflectedPolygonConstancy.lean | `d0cdee8c3007fc234ba80d779300537c7697b6c392079edd13c18ead07a26217` | `4c4754756e6d7df03e4b3c03bbc2254d5037691133dc4df47772fd403da3155e` |

## Exact rational scan: two bounded grids

The whole-boundary test now has a computational replay over rational
polygon shapes. Use the strict convex hull to remove redundant sites,
then map the first three consecutive extreme vertices to
(0,0), (1,0), (0,1), considering every cyclic start and both
orientations. The canonical rational coordinate sequence merges
precisely invertibly affine-equivalent hulls. The normalized ratio
area(reflected hull)/area(original hull) is invariant under this
change of chart.

Enumerate the 5×4 integer grid both by all 2²⁰ subsets and by the
closure identity conv(conv(S) ∪ {q}) = conv(S ∪ {q}) after each
additional input site. Both routes yield identical original
nondegenerate hull counts, affine classes, multiplicities, and
witnesses in the scan outputs. The second route also covers all subsets of the 6×5
grid (a space of 2³⁰ subsets) without expanding that redundant
space individually. Degenerate partial hulls are retained during
the incremental enumeration.

For each affine class, compare exact rational area readings at
vertices and edge midpoints first. For any surviving candidate,
check every event and the two trisections of each consecutive
gap. An independent implementation derives the area directly
from all directed maximal supporting pairs, rather than sorting
the hull with a monotone-chain algorithm. It replays every class
and every distinct geometric hull; its direct exclusion totals
match the affine-grouped results.

| Grid | Distinct nondegenerate hulls | Affine classes | Noncentral classes | Failed at vertices | Failed at midpoints | Noncentral constant |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 5×4 | 8,891 | 501 | 484 | 481 | 3 | 0 |
| 6×5 | 102,151 | 6,275 | 6,202 | 6,195 | 7 | 0 |

The larger grid contains the smaller one, so these counts must
not be added. In the larger grid all 99,902 noncentral original
hulls are excluded (95,992 at vertices; 3,910 at midpoints).
The single constant affine class is central: the same hexagon
class already verified at ratio 7/3 (94 hulls in this grid).
Other central classes fail, so central symmetry alone does
not guarantee the constant reading.

One important noncentral hexagon has the original vertices
(0,0), (1,0), (3,2), (3,3), (1,3), (0,2). Opposite vertex
sums are not all equal, so it is not centrally symmetric.
All six vertex readings have normalized ratio 34/13, but the
midpoint (2,1) of the edge between (1,0) and (3,2) has
ratio 28/13. This is a concrete example where vertex-only
sampling misses the variation. The seven vertex-equal
noncentral classes in the larger grid range from three
to eight vertices; all fail at an edge midpoint.

**Scope:** the finite, exact rational enumeration is a Python
computational replay using the previously Lean-checked finite
criterion. The individual grid calculations are not Lean
kernel replays. No noncentral counterexample was found within
these finite grids; Question 1a remains unresolved in general.

Reproduce from this directory with Python 3 (standard library only):

```sh
python rational_polygon_scan.py --width 5 --height 4 --verify --incremental --output 5x4.json
python rational_polygon_scan.py --width 6 --height 5 --verify --incremental --output 6x5.json
```

The [5×4 witnesses](rational_polygon_scan_5x4.json.gz) and
[6×5 witnesses](rational_polygon_scan_6x5.json.gz) retain each
canonical affine chart, representative vertices, class
multiplicity, and exact exclusion witness or constant reading.
The [replay script](rational_polygon_scan.py) uses no floating
point. The SHA-256 of the uncompressed 5×4 witness file is
`9b08a86f45a5b674de2e0da57c2fe1a435aff36107f78ee575cefd0b7e29fe16`;
for 6×5 it is
`030b67cdc0d621b071925d64401e96d82167feecc59fccc63ce48c7116b213cd`.

## Why three readings suffice: the affine slice argument

The grid is not needed to discover the reason for the midpoint
test. Align the motion along the longitudinal coordinate and
retain the transverse coordinate, initial longitudinal coordinate
and velocity as one fixed lifted point (y,u,w). The moving
observation is

    (y,u,w) ↦ (y,u+t w).

At any transverse height y the entire admissible lifted fiber is
fixed. Every longitudinal reading in that fiber is affine in t.
At an intermediate parameter αs+βt with α,β≥0 and α+β=1, recover
the same lifted point at s and t. Its intermediate reading is
exactly the convex combination of the two endpoint readings.

A compact convex fiber has an actual interval of longitudinal
values. Therefore the intermediate interval lies within the
interval formed by the corresponding combinations of its two
endpoint extrema. Its length is at most the same weighted
combination of the two original lengths. This holds also for
empty and singleton fibers. Integrating the lengths over the
unchanged transverse coordinate by Fubini proves that the actual
Lebesgue area is convex along the motion. No triangulation,
event enumeration or sampled grid is needed for this inequality.

For the reflected hull of any nonempty compact convex planar
body C, the fixed original copy lifts to (y,u,0); the reflected
copy about anchor c+t(0,1) lifts to
(2c_y−y,2c_u−u,2). The convex hull of those two fixed compact
convex sets is compact by the convex-join construction. The
longitudinal reading of that lift is exactly the original
reflected hull at every parameter. Hence its area is convex
along the horizontal anchor line. For a nonzero arbitrary edge
direction an invertible affine change of chart aligns the
direction horizontally; the previously proved affine area
transport multiplies the reading by one positive constant.

A convex scalar function with equal values at both endpoints
and the midpoint is constant throughout the segment. The
checked theorem establishes both directions. Thus the three
readings suffice on each edge; the larger finite event test
remains available but is unnecessary for deciding constancy
once the convexity argument applies. This explains why all
noncentral finite exclusions in the preceding search occurred
at vertices or midpoints.

[ReflectedAreaConvexity.lean](ReflectedAreaConvexity.lean)
checks 25 endpoints in Lean 4.33.1, trust zero, single thread,
exit 0, no warnings; only standard axioms. Its direct theorem
covers any compact convex planar body in the horizontal chart,
not only polygons. The earlier affine-transport theorem
supplies the change of chart; the general central-symmetry
implication is still unresolved.

| File | SHA-256 source | SHA-256 check log |
| --- | --- | --- |
| ReflectedAreaConvexity.lean | `e5f6c79f8148de79af340564656f5fb6c39e7e32cc40add46448538cf48fd0fe` | `3d60c87ff63d8b6969a157b1564f415e018338739323ae727ea6154162734ab4` |

## Recovering the witnesses from equality

At fixed transverse height, write the actual longitudinal
intervals at s, t, and m=αs+βt as [l_s,u_s], [l_t,u_t],
and [l_m,u_m], with α,β strictly positive and summing to one.
The inequalities already proved are

    l_m ≥ α l_s + β l_t,
    u_m ≤ α u_s + β u_t.

If the width inequality is an equality, neither of these two
inequalities can have slack. Choose actual lifted points
attaining the lower and upper readings at m. Their readings
at s and t cannot be below the lower endpoint or above the
upper endpoint. Since their weighted readings attain the exact
combined endpoint and each weight is positive, both endpoint
readings must attain their respective extrema. The same lower
witness and the same upper witness therefore work throughout
the interval. The two witnesses need not be unique, and they
are not required to be the same point.

There is also a converse. If one lower and one upper lifted
point simultaneously attain the endpoint extrema, their
affine transport gives the exact intermediate interval and
width equality. Thus the missing relationship is recovered in
both directions.

The slice-width defect is nonnegative. Equality of the actual
integrated areas implies equality of almost every slice width:
positive defects cannot cancel one another. For a shadow with
nonempty interior we can remove the almost-everywhere exception.
Form the sectionwise mixture of the endpoint shadows, requiring
the two chosen points to have exactly the same transverse
height. The actual intermediate shadow is contained in this
convex set. A shared-extremizer slice gives exact containment in
the reverse direction at that height. If a point of the mixture
were outside the closed intermediate shadow, convexity and
nonempty interior would give an open gap, hence a positive-
measure interval of transverse heights having missing points.
This contradicts the almost-everywhere equality. The sets are
therefore exactly equal, and even the limiting transverse
heights have shared extremizers.

For the actual lifted reflection of a compact convex body with
nonempty interior, midpoint area equality is now equivalent to
the existence of simultaneous lower and upper extremizers at
every nonempty lifted transverse fiber. This result is stronger
than scalar convexity: it recovers what has to stay fixed when
the area does not change.

[ReflectedAreaEquality.lean](ReflectedAreaEquality.lean) checks
16 endpoints in Lean 4.33.1, trust zero, single thread, exit 0,
no warnings; only standard axioms. It imports
ReflectedAreaConvexity.lean and proves the actual Lebesgue-area
equality equivalence. No further grid expansion is involved.

| File | SHA-256 source | SHA-256 check log |
| --- | --- | --- |
| ReflectedAreaEquality.lean | `da4bc3cb7979608a026795ac437a2d9da3e76b3495f100da08a3c3ecfa03c989` | `52c04971d62a5fae2a4b5567429fa5fcb25acc04fbbaabdb62ce9bfc9505c64e` |

## Supporting edges and their opposite faces

Place the original supporting edge at height zero, with endpoints
(0,0) and (0,1), and retain the original body on the nonnegative side.
At the maximal height H, every lifted witness lies entirely in the
original opposite face; at −H every witness lies entirely in its
reflection. At height zero, equal endpoint and midpoint areas force
a common maximum arising from two actual original points strictly
above the edge, with positive weights whose heights balance. The
same witness must dominate both endpoint readings.

This excludes every body contained in a shear strip
0 ≤ x − ky ≤ 1, where y is height and x is the longitudinal coordinate:
the balanced heights cancel the shear contribution, but the positive
reflected weight makes the common maximum impossible. Consequently
the midpoint area is strictly below the average endpoint area. A body
with constant boundary reading must escape every such strip based on
each original supporting edge. In particular, a triangle or trapezoid
with the longer parallel face as the test edge is excluded, including
parallelograms. This is a continuous geometric obstruction, not a grid
test or a general proof of symmetry.

[ReflectedSupportingEdge.lean](ReflectedSupportingEdge.lean) checks
12 endpoints in Lean 4.33.1, trust zero, single thread, exit 0, no
warnings; only standard axioms. It imports ReflectedAreaEquality.lean.

| File | SHA-256 source | SHA-256 check log |
| --- | --- | --- |
| ReflectedSupportingEdge.lean | `16d24fddc50c02823e9152d881f23cbd2fe82506d6977393ab57ea740076a7e7` | `7b6f7d0dda127867dc9c7385662db107a1373c1430dd8e767ed53642c21098ff` |

## All convex quadrilaterals

The actual intersection of the two diagonals is the affine origin.
Write their endpoints as −a and c along the first independent direction,
and −b and d along the second, with all four lengths positive. Choose
the longer end of each diagonal. The selected vertices are adjacent;
relative to each selected signed endpoint, the opposite endpoint has
ratio in [−1,0]. If u and v are the two signed coordinates normalized
by those selected ends, then the invertible chart
(y,x) = (1−u−v, (1−u+v)/2) sends the selected ends to (0,0) and (0,1),
and both opposite ends into y ≥ 0, 0 ≤ x ≤ 1. Convex closure keeps
the entire original body inside that strip.

Equivalently, in an arbitrary edge chart, a vertex (y,x) with y > 0
permits precisely (x−1)/y ≤ k ≤ x/y. The other two vertices admit one
common shear exactly when the larger lower endpoint does not exceed
the smaller upper endpoint. The diagonal choice constructs such an
edge for every convex quadrilateral, not just one with parallel sides.

The strip obstruction gives a strict midpoint drop. The proof transports
reflection, convex hull, midpoint and boundary exactly through the
invertible chart, and carries the strict area comparison back with one
absolute determinant factor. The original two endpoints and midpoint are
actual boundary points. Thus a full-dimensional convex quadrilateral
with crossing diagonals cannot have constant reflected-hull area on its
boundary. No shape sampling is needed.

[QuadrilateralEdgeStrip.lean](QuadrilateralEdgeStrip.lean) checks
23 endpoints in Lean 4.33.1, trust zero, single thread, exit 0,
no warnings; only standard axioms.

| File | SHA-256 source | SHA-256 check log |
| --- | --- | --- |
| QuadrilateralEdgeStrip.lean | `76650e15743b6c557500413f2c1efe261307b89771c714adb155d89c68d50cdd` | `ae3cf94b54c1f420aed4b626623ada3b8d02e221e485672e83e17ff89edae03b` |

## Recover the actual pair of supporting vertices

For a normalized supporting edge with endpoints (0,0) and (0,1),
the shared center-fiber maximum must retain two original points
p=(h_p,x_p) and q=(h_q,x_q), both strictly above the edge, with
positive weights balancing their heights. Let

D = h_p + h_q,
K_t = x_p + x_q − 2t,
U_t = h_q x_p − h_p x_q + 2t h_p.

Replacing either original point by another point z=(h_z,x_z) cannot
improve the maximum. Clearing only the positive common denominator D
gives the exact support inequalities

2tD − U_t ≤ D x_z − K_t h_z ≤ U_t

for t=0 and t=1, and hence for every t between them. The same p and q
attain opposite bounds. Conversely these inequalities bound every
actual balanced lifted point and reconstruct the shared upper and
lower center-fiber witnesses.

The two original directions are independent because the slope
numerators differ by exactly two. The sum of the two supporting
functionals has p as its unique maximum and q as its unique minimum.
Convex closure cannot introduce a new unique extremizer, so in a
polygon these must be two distinct actual original generating vertices,
not arbitrary points that happen to have the same projected reading.
The inequalities need be checked only on the original generators;
convex closure preserves them. Thus the exact center-fiber test is one
ordered vertex-pair test with the original vertices strictly above the
edge, with no coordinate-grid sampling.

Full boundary-area constancy requires this test on every edge, but
passing it at the center fiber only does not establish shared extrema
at all other heights. The distinction is retained.

[SharedEdgeVertexPair.lean](SharedEdgeVertexPair.lean) checks
22 endpoints in Lean 4.33.1, trust zero, single thread, exit 0,
no warnings; only standard axioms.

| File | SHA-256 source | SHA-256 check log |
| --- | --- | --- |
| SharedEdgeVertexPair.lean | `c24e2ef0d018880970f6f1938b1b42cd6036470158ec09a80b11abeb4d67de52` | `414695f593455d9e3dcf6e5d298f6b14e32884f5e743ee238c65f3f7be09be28` |

## Pentagons: the original cyclic relationships give a contradiction

The recovered shared pair cannot itself be adjacent. Its common
support direction puts its two endpoints on opposite parallel
supporting lines. If they were an original edge, a shear in that
edge's exact affine chart would put the entire body in the forbidden
strip, causing a strict midpoint drop.

For a convex pentagon labeled A,B,C,D,E cyclically, the edge AB leaves
only C,D,E above its line. C,D and D,E are adjacent, so the shared pair
must be C,E; the signed orientation fixes C as the upper and E as the
lower witness. Denote by [XYZ] the oriented doubled area of triangle
XYZ in the original cyclic chart. The retained support inequalities
at the two anchor endpoints give

[EAB] + [ABC] ≤ [ACE],
[EAB] + [ABC] ≤ [BCE].

The same two inequalities hold on every cyclic edge. Affine transport
keeps the original vertices, signed determinants and area equality
tied to the same body.

Choose a largest alternating-vertex triangle by cyclically relabeling
it ACE. The edge EA then also requires
[EAB] + [DEA] ≤ [ABD]. Maximality gives [ACD] ≤ [ACE].
The rank-two determinant identity is

[ACE][ABD] = [EAB][ACD] + [ABC][DEA].

But [EAB] and [DEA] are strictly positive; the first edge inequality
forces [ABC] < [ACE]. The right side is therefore strictly less than
[ACE]([EAB]+[DEA]), contradicting the EA edge inequality. All strictly
convex pentagons are excluded, not just regular or rational examples.
The final Lean statement uses the cyclic hull, actual supporting
sides, positive off-edge triangle determinants, compactness and
nonempty interior. No coordinate grid or enumeration is involved.

[PentagonPairRestriction.lean](PentagonPairRestriction.lean) checks
23 endpoints in Lean 4.33.1, trust zero, single thread, exit 0,
no warnings; only standard axioms.

| File | SHA-256 source | SHA-256 check log |
| --- | --- | --- |
| PentagonPairRestriction.lean | `8f57e1f9d65adbdad3cb5fb57de86d3c75069368dcd16c5de558e651a113ed50` | `99f8cf066b5d0dd02ed8ba00a06e9a107b729bfced44c21e556f4874a216260d` |

## Hexagons: opposite-pair arrangement forces central symmetry

Six vertices are the first surviving polygon size. For an edge AB of
a strictly convex cyclic hexagon ABCDEF, the distinct nonadjacent
shared pair can only be C,E; C,F; or D,F (the actual orientation
selects the order). The normalized three-candidate theorem retains the
supporting-side and signed-orientation hypotheses.

The center-fiber pair condition can be transported without any
coordinate chart in the statement. For recovered pair p,q, let
m = (p+q)/2. At each original anchor x and every original vertex z,
the condition implies

|[mxz]| ≤ |[mxp]|.

Here brackets are oriented doubled triangle determinants; the common
nonzero affine determinant factor cancels. Equivalently, use twice
the centered vectors 2x−p−q and 2z−p−q and the actual displacement
p−q.

Suppose every edge has its opposite-vertex pair: CF for AB, DA for
BC, EB for CD, FC for DE, AD for EF and BE for FA. Put
u=A−D, v=B−E, w=C−F. Comparing the four original cross-readings
at a time gives det(u,v) ≤ det(u,w), the reverse inequality, and
the corresponding equalities with det(v,w). Thus all three positive
diagonal determinants agree. Equality forces the midpoint displacement
cross-readings to vanish rather than merely remain bounded.

In particular, write R=B+E−C−F and S=A+D−C−F. The actual equalities
give det(u,R)=0, det(S,R)=0, det(v,S)=0 and
det(w,S−R)=0. If R were nonzero, the first two force S parallel to u;
the independent direction v then gives S=0, and the independent
direction w forces R=0, a contradiction. Consequently R=0, and
the two independent remaining directions give S=0 as well. The three
original opposite midpoint sums agree, and central reflection preserves
the entire original convex hull exactly.

This closes the all-opposite-pair branch, not the general hexagon case.
A short-diagonal selection on any one edge is the remaining gate.

[HexagonOppositePairs.lean](HexagonOppositePairs.lean) checks
23 endpoints in Lean 4.33.1, trust zero, single thread, exit 0,
no warnings; only standard axioms.

| File | SHA-256 source | SHA-256 check log |
| --- | --- | --- |
| HexagonOppositePairs.lean | `1ef7ee3a950d2796fa712b956a5359bcc370b2882eeaab1264c7b21786f87a0c` | `3db5ab7577cadec141268661f41584b156f6ab04d69b2514751effcf9614849d` |

## Hexagons: both short-pair branches excluded

Retain the ten actual determinants [0ij] from the original first
vertex. Every oriented triangle [ijk] is exactly
[0ij]+[0jk]+[0ki], and the five rank-two Plücker relations follow
from the same actual planar displacement vectors. For an edge with
ordered pair p,q and anchor x, the coordinate-free centered gate is

−[xpq] ≤ [xzp]+[xzq] ≤ [xpq]

for every original vertex z, with the original signed orientation.
This is the earlier centered determinant test written entirely on
the original triangles.

Assume the short pair CE on AB. Each of BC, CD and DE has just the
three already recovered pair choices. Those four neighboring edges
suffice: the exact structural decision tree has six branch points,
nine linear contradiction leaves, and four rank-two contradiction
leaves. Each leaf is a finite nonnegative polynomial identity over
the real determinant coordinates. Linear/quadratic cone calculations
were used to find the rational coefficients; Lean independently checks
the actual identities, nonnegative factors, and the strict positive
determinant contradictions. There is no coordinate scan, grid bound,
or solver-trust assumption in the mathematical proof.

Cyclic rotation transports the exclusion to any original edge.
Reversing the cyclic labels and reversing the orientation sign excludes
the other short pair DF. Hence the only surviving selection on every
edge is the opposite pair. The previous common-midpoint theorem now
applies to the actual original hexagon, not a weakened abstract
candidate: the final theorem `strict_hexagon_constant_symmetric`
establishes central symmetry of the original convex hull under the
constant reflected-hull boundary area hypothesis, for a strictly
convex cyclic hexagon with actual supporting edges, positive cyclic
triangle orientation, compactness and nonempty interior.

[HexagonShortCertificateSplit.lean](HexagonShortCertificateSplit.lean)
checks the 13 contradiction leaves and their decision-tree
composition (14 endpoints). [HexagonShortExclusion.lean](HexagonShortExclusion.lean)
checks the original-coordinate recovery, rank-two identities,
rotation/reversal, exact pair-choice transport and final original-body
symmetry (20 endpoints). Both passed Lean 4.33.1, trust zero, single
thread, exit 0, no warnings; only standard axioms.

| File | SHA-256 source | SHA-256 check log |
| --- | --- | --- |
| HexagonShortCertificateSplit.lean | `96f983c7ba5354833e1df8b8a435ca4ebfc6f3fcaa2cd4ca87b8fd592d5ca3d9` | `0833d52001c690f0cf3ee90d9fadb1c48c9dfa0b53b2ea8014fcf6aab208ba` |
| HexagonShortExclusion.lean | `9e7b5ae0b8ac6e730ffd18d251f364e0c8b56b6480e5ad2bdcf1d390bd4a6dfa` | `b3318716d524a39d01b5e56900b5ff48390103bd3241478f6206694d949f2369` |

## Seven vertices: balance-direction obstruction

The polygon-size-dependent pair test can be replaced by a stronger
structural observation. A line through an original boundary anchor
is balanced if it is halfway between its two original parallel
supporting lines. In an original supporting-edge chart any balanced
nontrivial linear functional has a nonzero longitudinal coefficient,
so it can be read as x−ky. If two different slopes balance the same
anchor, monotonicity with nonnegative heights forces their original
maximum and minimum to agree. The extremizers must then lie on the
original zero-height edge. They give a forbidden edge-spanning strip.
Thus a constant-area body has only one balancing direction at each
boundary anchor, up to a nonzero scalar.

For an interior point of an original edge, the recovered center-fiber
pair has a unique upper and lower supporting vertex. A strictly positive
interpolation of the independent endpoint normals forces both endpoint
equalities at any tied extremizer; their independence recovers the
same original point. By uniqueness of balancing direction, every
balanced functional there has unique extrema. Therefore a balanced
midline perpendicular to an original edge normal cannot cross the
relative interior of another original edge: its tied original
supporting edge vertices would violate uniqueness.

Apply this to every original edge of a strictly convex cyclic
heptagon. Each edge normal has a minimum and maximum on the original
carrier, with strict separation. Its midline cannot cross any edge
strictly from below to above, in either direction. On the actual
cyclic vertex sequence choose the first exit from the positive sign
and the first exit from the negative sign. Both are original zero
readings, and they are distinct because their predecessors have
opposite signs. Hence each edge direction has at least two original
midline vertices.

If two midlines share a vertex their directions must be parallel,
by the recovered direction uniqueness. Distinct parallel supporting
edges of a strict cyclic convex polygon point in opposite directions;
there can be at most two per parallel class. Seven original edges
therefore supply at least four distinct direction classes. Their
midline vertex sets are disjoint and each contains at least two
vertices. This would require eight original vertices.

The final Lean theorem `strict_heptagon_not_constant` excludes the
whole strictly convex heptagon family using compactness, nonempty
interior, actual supporting sides and strict oriented off-edge
determinants. No six-way pair enumeration or coordinate grid is
needed. The counting argument suggests a general parity result,
which is separated as the next verification gate.

[PolygonBalancedDirections.lean](PolygonBalancedDirections.lean)
checks 13 endpoints: direction and support-extremizer uniqueness,
affine transport and the interior crossing obstruction.
[HeptagonOddDirections.lean](HeptagonOddDirections.lean) checks
18 endpoints: the actual support midlines, cyclic two-zero argument,
parallel direction multiplicity and original heptagon contradiction.
Both passed Lean 4.33.1, trust zero, single thread, exit 0, no warnings;
only standard axioms.

| File | SHA-256 source | SHA-256 check log |
| --- | --- | --- |
| PolygonBalancedDirections.lean | `2438d0d07253f241487168ead16b0e15d702cd9ac42e80e2e833cb1d5384aff1` | `6edbf10569826090a12956f4484105971c001fb998e9420c8a55b6918f92fa55` |
| HeptagonOddDirections.lean | `013e085fd6fcd20eb3ad0e34e3427335f090be2eeaa8b800b87725da01be6a69` | `adeab69f2d3dfac26dec869c606da131cf705ec5edbf0a6b8eca53a5f75a163f` |

## Every polygon size: exact incidence and parity

The seven-vertex argument does not depend on seven. Retain the original
cyclic polygon with n ≥ 3 vertices and its actual supporting edges.
For each edge normal, take the line halfway between its minimum and
maximum readings on the body. Constant reflected-hull boundary area
prevents that midline from crossing the interior of any original edge.
It must therefore contain at least two original vertices.

Count the same incidences in two directions:

- Each of the n edges has at least two original vertices on its midline.
- Each of the n original vertices belongs to at most two edge midlines:
  sharing a vertex forces the normals to be proportional, and a strict
  polygon has at most two edges in any parallel direction.

The total is both at least 2n and at most 2n. Equality forces exactly
two incidences at each edge and at each vertex. Every edge has a unique
distinct parallel partner, pointing oppositely. The partner map is an
involution with no fixed point, so n is even. This excludes **every
strictly convex odd-sided polygon**, not just the pentagon and heptagon.
It also constrains every even-sided candidate without testing coordinates.

[PolygonOddDirections.lean](PolygonOddDirections.lean) generalizes the
geometric and cyclic arguments to Fin (n+3), with no fixed-size enumeration.
[PolygonDirectionCount.lean](PolygonDirectionCount.lean) checks the
double count, exact incidence, unique partner and parity; the final
theorems use the original convex hull, compactness, nonempty interior,
actual supporting sides and strict oriented off-edge determinants.
25 declarations passed Lean 4.33.1 at trust zero, single thread,
exit 0, no warnings, only standard axioms.

| File | SHA-256 source | SHA-256 check log |
| --- | --- | --- |
| PolygonOddDirections.lean | `5e0b9e47680960afe12502793ae2522068105e42789797eb6701b72d47d01e94` | `6b7e408f5293dbf64ed8f304563a981d88cf06881d82fe0544819f45b83ae999` |
| PolygonDirectionCount.lean | `c800ba5766475841395415b54c69625faf98c41084874a5e5c52d632e7c32bdc` | `6dc9bb9e4cfca78293d3b89c1f16fb6ad610f3f4e40ac1a3cbdb6ffcc15ef045` |

## Recover the opposite edge in the original cycle

For an edge i, use its signed determinant normal to read successive
original edge displacements. The end of each positive increment is
higher than its beginning; each negative increment descends.

A strict sign reversal at a vertex would be a strict local extremum.
The two actual supporting halfplanes make it a global extremum.
The minimum is exactly the original supporting edge, and the maximum
is exactly its opposite parallel supporting edge. A strict reversal
cannot occur there: one incident edge has zero normal increment.

Consequently the unique parallel partner divides the cycle into a
strictly ascending and strictly descending arc. Partnering every edge
reverses its signed normal increment, giving a bijection between the
two arcs. Their cardinalities are equal. The partner of edge i is
therefore exactly edge i+n/2 modulo n, not merely an unspecified
parallel edge.

If these paired displacement vectors are equal with reversed signs,
the sum of each pair of opposite vertices is invariant under the next
edge step. Every pair then shares the same midpoint, and the affine
reflection through that point carries the entire convex hull onto
itself. This last implication is proved with equality of displacements
as an explicit hypothesis; the preceding argument has only established
opposite proportionality.

[PolygonCyclicPairing.lean](PolygonCyclicPairing.lean) checks 12
declarations: local/global extrema, opposite support face, signed arcs,
the half-cycle pairing, common midpoint, and actual hull reflection.
Lean 4.33.1, trust zero, single thread, exit 0, no warnings, standard axioms.

| File | SHA-256 source | SHA-256 check log |
| --- | --- | --- |
| PolygonCyclicPairing.lean | `d81807a886de32b4a1ec490a8cd1e9cbae601c102dedac7c12ce87da30c8377b` | `113df41a0d5fa6fd72e5910513a8fc49d285c570528cacc3fd1ae2523e912c19` |

## Whole-edge constancy forces parallel support chords

Use the original affine edge chart with the edge from (0,0) to (0,1)
and all original sites at nonnegative transverse height. Let p and q be
the same recovered upper and lower source sites for the endpoint
parameters, at positive heights a and b. The lifted original/reflected
join has velocity 0 for a fixed site and 2 for a reflected site.

The upper extremal witness at any transverse height y now has exact
velocity

    V(y) = 2                     if y < −b,
           2(a−y)/(a+b)         if −b ≤ y ≤ a,
           0                     if a < y.

Above the bridge, convex interpolation from the fixed support site
dominates any mixed witness at both parameters. Below the bridge the
reflected source does the same. Inside the bridge the original
supporting line forces the exact mixture. Reflection of the lift
recovers the lower velocity as 2−V(−y). Thus the exact change of
each slice width from parameter 0 to parameter 1 is

    V(y) + V(−y) − 2.

If a>b every slice width is nondecreasing, and on the entire nonempty
central interval |y|<min(a,b) the increase is the positive constant
2(a−b)/(a+b). If a<b all inequalities reverse. Equal endpoint area
and simultaneous full-fiber witnesses rule out both strict inequalities:
Fubini and equality of the nonnegative integrals would require equal
width almost everywhere, contradicting the central interval of
positive Lebesgue measure. Hence a=b, and the chord joining the
recovered source sites is parallel to the original edge.

[PolygonSupportVelocity.lean](PolygonSupportVelocity.lean) checks the
exact full-carrier velocity and equal-area height theorem.
[PolygonEqualSupportHeight.lean](PolygonEqualSupportHeight.lean) joins
it to the actual normalized edge with midpoint and endpoint area
constancy. Nineteen declarations passed Lean 4.33.1, trust zero,
single thread, exit 0, no warnings and standard axioms.

| File | SHA-256 source | SHA-256 check log |
| --- | --- | --- |
| PolygonSupportVelocity.lean | `e3ee06225ff66012b63acf53fe34f1748a6207aa08ad512feecbf1fdbd245c80` | `752ede6c0d67a7edb8199ea0cfc029ea4813f61002a92c5e4ed7e658db8399bf` |
| PolygonEqualSupportHeight.lean | `09a9b0652cb040c843578e12b63c32054fd4c5591cc8b089d5b5d468104f646a` | `447f98097f747849a78c5f9e4d3547ba786ab43fc20b100c35c1d6473e43fea9` |

## Exact antipodal vertex pairing

Take two edge normals and normalize their exact minimum and maximum
readings to −1 and 1. Their joint affine reading of the original hull is
a convex subset of the unit box touching all four sides. Joining a
vertical-side point to the opposite horizontal-side point recovers an
actual horizontal-midline point on the same weak side; the two recovered
points enclose the box center. Consequently the two original midlines
intersect in the original convex hull, even without central symmetry.

Each midline contains exactly two original vertices. The two incident
supporting normals at any strict vertex make it an extreme point of
the actual hull. Thus its two midline vertices recover the entire chord,
including all points between them and no extensions. Distinct directions
cannot share an original midline vertex, so the intersection of their
chords lies strictly between both pairs of endpoints. Each distinct
direction therefore has one original midline vertex on each strict side
of any other midline. Opposite parallel normals have identical midlines.

Count signed vertex incidences: every original vertex lies on exactly
two edge midlines and every row has two vertices. Each row contributes
zero to the signed sum in a given direction (opposite signs or two
zeros). Exchanging the finite sums proves equal counts of positive and
negative original vertices on either side of that midline.

There are precisely two zero readings in the cycle. A strict sign
crossing between consecutive vertices is impossible. Thus the two
nonzero arcs each have a constant sign, and their equal cardinalities
force the two zero vertices to be exactly half a cycle apart. The
original midline chord endpoints are antipodal in the cyclic index.

[PolygonMidlineCrossing.lean](PolygonMidlineCrossing.lean) checks the
box center, original vertex extremality, exact chord, and strict
crossing. [PolygonMidlineCount.lean](PolygonMidlineCount.lean) checks
signed incidence cancellation. [PolygonBalancedVertexCount.lean](PolygonBalancedVertexCount.lean)
joins it to the original geometry. [PolygonMidlineAntipodes.lean](PolygonMidlineAntipodes.lean)
recovers the half-cycle vertex pairing. Twenty-four declarations
passed Lean 4.33.1, trust zero, single thread, exit 0, no warnings,
standard axioms.

| File | SHA-256 source | SHA-256 check log |
| --- | --- | --- |
| PolygonMidlineCrossing.lean | `90bf9993f94c4e19a25c67f0ea9c3d9a1be5ed84e380574a6280a0fd8682a1ed` | `b1ca0a30906d871bc09dfc84a894f371e204755a1e910aab707be730517ed2af` |
| PolygonMidlineCount.lean | `9843ca2651ccdaee14d9d5fa32dbe258fb7e32976159be221be5cc9c2af72710` | `a4f4964a2f172163995acd896b759ddd0595c0440aa9bdaf28e50c99832e2485` |
| PolygonBalancedVertexCount.lean | `0286702ad7b3b685f7f8ce796001aa6aba9d0608d47ca8dd8de679b23025b240` | `563d1921805e966e14038f6f2ab9fc66a1de11d61ac90eb456d8637c7bd084ca` |
| PolygonMidlineAntipodes.lean | `64786ec5ce02994fce8d205750a9cfa7f454e1db043499b23e0df26b8466f434` | `c72fa1272f923ac9957b3afd7a309432c7ef9d952b6870122444c06ee552ab37` |

## Central symmetry of the original polygon

The unique upper and lower supporting vertices at the interior of an
edge are exactly antipodal. At a unique maximum the incoming normal
increment is positive and the outgoing increment negative. Half-cycle
edge pairing reverses both signs, producing a local minimum at the
opposite vertex. The incident supporting halfplanes make that
minimum global; uniqueness identifies the actual opposite source.

For any original edge, recover the same support pair in its affine
chart and use whole-boundary area equality to force equal transverse
heights. Returning to the original coordinates gives a chord parallel
to that edge. Each of the two antipodal source vertices belongs to an
actual midline; its paired endpoint is already uniquely determined
by the cyclic half-offset. The chord therefore is the corresponding
midline, and parallel direction recovery identifies it with the
halfway line of the original edge.

At either endpoint a and its opposite vertex a', two original
linear readings now retain the same sum:

- The edge normal reads the minimum and maximum at a and a', and
  the halfway value at the two recovered supporting vertices p and q.
- The unique balanced direction through a also contains a'. The
  support-pair balance gives the same value at the midpoint of p and q.

These two readings are independent: the edge direction is in the
kernel of its edge normal, but the support reading on that direction
is the strictly positive sum of the two source heights in the chart.
Therefore

    a + a' = p + q.

The same equality holds at the other endpoint of the edge, with
the same p and q. Subtracting the equal sums shows that every opposite
edge displacement is exactly the negative of the original edge
displacement. This is equality, not merely proportionality.
The opposite displacement theorem then gives a single midpoint and
affine central reflection of the entire original convex hull.

[PolygonAntipodalSupport.lean](PolygonAntipodalSupport.lean) checks
11 declarations, including the final strict_polygon_constant_symmetric
for Fin (n+3). Lean 4.33.1, trust zero, single thread, exit 0,
no warnings, standard axioms. The assumptions explicitly retain
the original convex hull of the cyclic vertices, actual supporting
sides, compactness, nonempty interior, strict positive oriented
off-edge determinants and constant reflected-hull boundary area.
No fixed polygon size, coordinate grid or unchecked area formula is
used in the final declaration.

| File | SHA-256 source | SHA-256 check log |
| --- | --- | --- |
| PolygonAntipodalSupport.lean | `b9ac47c7e75965f9a7bc3845d2ce06ee1383a178ea5ad81366102ae73768f2a4` | `67091ebf558ac9c2c1c4075d46031fb419940b4f0820ed47ed1fee58af6256e6` |

## Continuous counterpart: reciprocal affine diameters

For a compact strictly convex planar body, every nonzero linear
reading has a unique maximum and minimum. Otherwise two distinct
maxima would have an interior midpoint, where a nonzero linear
functional cannot attain its maximum. At a differentiable regular
boundary point, both supporting normals annihilate the same nonzero
tangent; the two original normals are proportional. These are
separate checked facts: strict convexity alone does not assert
smoothness.

An affine diameter is the chord between opposite supporting sites.
Such a chord maximizes length in its own direction: comparison in
its supporting normal bounds every positive scalar multiple by one.
If two affine diameters are parallel, the converse comparison forces
equal length, and uniqueness of the supporting points identifies the
unordered endpoint pair. This recovers the continuous counterpart
of the polygon's cyclic pairing without a finite vertex count.

The remaining first-variation gate is now explicit. Given the original
opposite support pair x,x' for normal L, recover the opposite-support
pair p,q for a balanced normal M through x. In addition to the balance

    M(p) + M(q) = 2 M(x),

show that constant reflected-hull boundary area forces

    L(p) = L(q).

The latter is tangential stationarity: the supporting chord is
parallel to the tangent line at x. It is a hypothesis of the
continuous reduction, **not yet a consequence proved from constancy**.

Apply the same gate at x'. The two resulting affine diameters are
parallel, so they coincide; regular support normal uniqueness gives
M(x)=M(x'). Apply the gate again at p. The parallel-diameter uniqueness
now recovers x,x', proving L(p)+L(q)=L(x)+L(x'). The two original
independent readings identify their common midpoint:

    x + x' = p + q.

In particular the original L-support strip contains an affine diameter
on its exact halfway line. This is the hypothesis of the classical
Falkoner/Khassa central-symmetry criterion, as stated in V. Soltan,
[Centrally symmetric convex sets, §6.2](https://www.mathnet.ru/links/225bad8c63224f204a00cdbc3c8749ea/basm624.pdf#page=8).
The literature implication is cited here, not kernel-checked by these
files. The Lean work proves the continuous reduction to that criterion
for each nonzero support direction, conditional on the tangential gate.

[SmoothMidlineReciprocity.lean](SmoothMidlineReciprocity.lean) checks
parallel-diameter recovery and reciprocal midpoint.
[SmoothSupportNormal.lean](SmoothSupportNormal.lean) checks regular
boundary tangent uniqueness through the real derivative at a support
maximum. [SmoothMidlineCriterion.lean](SmoothMidlineCriterion.lean)
checks actual opposite-support existence and uniqueness for compact
strictly convex bodies with nonempty interior, and the joined
halfway-diameter condition. Eighteen declarations passed Lean 4.33.1,
trust zero, single thread, exit 0, no warnings, only standard axioms.

| File | SHA-256 source | SHA-256 check log |
| --- | --- | --- |
| SmoothMidlineReciprocity.lean | `0fdfc9a7cf2d3eb18e18bc5880ab85eb912212ed4016b7719735ae501fade002` | `d1bda4e5ed37db857a796bdaba80e1140afb946b6da51b93b9bf998d77190a38` |
| SmoothSupportNormal.lean | `5ff2e43d7148bc5225d6d782895cdd1e8f8ab3fd7583ce8c21b898a1d9c00e09` | `4527d8274df1118e5a73462c1e01ea1b569e612272c16d2052b8cbd2b249109f` |
| SmoothMidlineCriterion.lean | `767a502def1c9d381ce0d7d1ddddeaaf83df3d37823a617fc1ab51342dbfb52d` | `c981df4b7cf3a73ba7bd2ff0ea82e44121581b9ba2d55d4918de1be63afa98d1` |

## Actual single-anchor tangent stationarity

The smooth case no longer requires simultaneous extremizers at two
different anchors. At the original anchor 0, use the tangent chart
with nonnegative heights, unique zero-height contact and a regular
boundary path whose initial velocity is (0,1).

First recover the actual balanced supporting direction. The upper
and lower support readings are Lipschitz in slope because the
original body has bounded height. Their sum changes sign as the
slope varies from sufficiently negative to sufficiently positive, so
continuity gives a zero. Compact strict convexity gives unique
opposite extremizers p and q. Both have positive transverse height:
if one had height zero it would be the original anchor, and balance
would make the two support readings equal, a contradiction.

Using only this pair at parameter zero, recover an upper extremizer
at every nonempty lifted fiber. With a=p.1 and b=q.1 its velocity is
the clipped affine function

    V(y) = 2                     if y < −b,
           2(a−y)/(a+b)         if −b ≤ y ≤ a,
           0                     if a < y.

The exterior witnesses are fixed or reflected pure sites, recovered
by convex interpolation and the supporting line comparison. The
bridge witness is the exact convex mixture. Reflection recovers the
lower extremizer at zero. Both old points remain admitted in the
unchanged lifted fiber at every new parameter t, whether or not they
remain extrema. Therefore the new actual width is bounded below by

    old width + t [V(y)+V(−y)−2].

When a>b take t>0; when a<b take t<0. The bracket has the corresponding
sign everywhere and the gain is strictly positive and constant on
the central interval |y|<min(a,b). Fubini gives the exact linear lower
bound on real reflected-hull area:

    area(t) ≥ area(0) + t · [2(a−b)/(a+b)] · [2 min(a,b)].

The tangent anchor is not assumed to lie on the boundary for nonzero
t. The horizontal shadow convexity theorem transports through an
invertible affine chart to every anchor line, so original reflected
area is a finite convex function on the planar carrier and is locally
Lipschitz. The actual regular boundary path differs from its tangent
line by o(t). Boundary constancy consequently forbids either strict
linear increase above. Thus a=b.

[SmoothTangentWitness.lean](SmoothTangentWitness.lean) checks witness
recovery at the single anchor and later admission, not continued
extremality. [SmoothTangentArea.lean](SmoothTangentArea.lean) checks
the actual slice and integrated area lower bounds.
[SmoothAnchorStationarity.lean](SmoothAnchorStationarity.lean) checks
global anchor convexity, local Lipschitz regularity and the
contradiction for an actual differentiable constant-area path.
[SmoothBalancedSupport.lean](SmoothBalancedSupport.lean) checks
balanced direction existence with compact strict convex support
pairs, and joins it to the normalized tangent-gate result.
Nineteen declarations passed Lean 4.33.1, trust zero, single thread,
exit 0, no warnings, only standard axioms.

| File | SHA-256 source | SHA-256 check log |
| --- | --- | --- |
| SmoothTangentWitness.lean | `578a7ad540a59c6218cfcf69716eed02e95d8708c71aa374ea52aee0baf1267b` | `dd0d52445b5dd40beaa98dcc758abcda282d4b8f493ea7c15b33f324b2135e3c` |
| SmoothTangentArea.lean | `036a26282874f88a37736c485831420d51b77dec367a52b3b62d2a63e53bedce` | `7e50a1a5b4f91ee1bd23b4f7e9be8615e7cdbecb2cf4756068a82387c34ae176` |
| SmoothAnchorStationarity.lean | `c7e6d8b5f8b2b5e2cc081829295f8a9ae0770b55356036fb2efcab6861a6d5d6` | `1bbafd06fedd05f5394f38d85519c4857b175cf4eaff3a29301d5a87bfaf6ee5` |
| SmoothBalancedSupport.lean | `6228d01eede6202111112342476e0f4fe4c186786d945456ccb6e283817f8d19` | `aab846fbbd44e512a067ba6d2ddfa0a3fb408099e451f105a3250eb5ab5eeaf4` |

## Original-coordinate smooth midpoint recovery

Choose the actual support pair x,x′ for a nonzero linear reading L.
A regular boundary curve through x has a nonzero derivative v,
and maximality gives L(v)=0. The opposite displacement u=x′−x
has L(u)<0. Therefore u and v are independent, and the chart

    f(s,t) = x + s u + t v

is invertible. The original body becomes D=f⁻¹(K), with every
point of D at nonnegative first coordinate and exactly one contact
at zero. The original opposite endpoint becomes (1,0). The
boundary path through x becomes a path through zero with tangent
(0,1). Reflected-hull area is multiplied by the absolute determinant
of the linear part; hence constant original area gives exactly the
constant-area hypothesis of the normalized tangent gate.

The gate recovers two supporting points p,q of D, with equal first
coordinates and balanced readings. Returning to K preserves the
support inequalities, their unique contact sites, and the midpoint
equations. In every original direction L, the actual affine
diameters x,x′ and f(p),f(q) therefore share their midpoint:

    x + x′ = f(p) + f(q).

The chord f(p),f(q) lies on the exact halfway line of the original
L-support strip. [SmoothAffineMidline.lean](SmoothAffineMidline.lean)
checks area transport, exact transport of the support pair, the
original TangentialGate and the joined midpoint criterion (four
declarations, Lean 4.33.1, trust zero, single thread, exit 0,
no warnings, only standard axioms).

The classical [halfway-affine-diameter symmetry criterion, §6.2](https://www.mathnet.ru/links/225bad8c63224f204a00cdbc3c8749ea/basm624.pdf#page=8)
now applies to the smooth strictly convex planar case, with the
explicit regular boundary hypothesis in the Lean statement. This
last implication is a literature result, not a separate Lean replay.

Source SHA-256: `61e372b8ae6a2272ba0312ad00ae36c3f2d11ea313bff326db3201786e5041d1`.
Check log SHA-256: `cfc242d8dd1b7b1c7cbfdc82ad15ca5b17eb772708d624285545318964b7abe7`.

## Nonsmooth support-face stationarity

The original area gain remains valid for any compact convex planar
body with the retained positive-height supporting witnesses p,q.
It does not require strict convexity. A one-sided path through the
anchor with tangent (0,s), s=1 or −1, permits only the corresponding
sign of the height difference:

    s (p.1 − q.1) ≤ 0.

This follows from the same signed linear area gain and the o(t)
remainder on the half-line t≥0. Two opposite one-sided paths
along the same support line force p.1=q.1. At a corner the two
actual support directions need not lie on the same line, so their
inequalities must not be identified.

The compact upper and lower support readings still admit a balanced
direction at a uniquely exposed anchor of a full-dimensional body;
strict convexity is not needed. Keep the entire two supporting
faces instead of selecting an arbitrary unique maximizer. If each
face has at least one positive-height witness and the opposed
one-sided paths are available, both faces must have exactly one
point. For example, combine any other upper face point with the
positive-height witness by taking their midpoint. The midpoint
remains in the original face and has positive height, so it also
passes the height-equality gate. The height and the same linear
reading recover the original point exactly. The argument includes
other face points at zero height, without deleting them.

[OneSidedSupport.lean](OneSidedSupport.lean) proves the one-sided
signed constraint and the paired-path equality.
[BalancedSupportFaces.lean](BalancedSupportFaces.lean) proves the
balanced-face witness, existence without strict convexity, full
face recovery from equal heights, the one-sided face inequality
and the paired-path singleton theorem. Seven declarations passed
Lean 4.33.1, trust zero, single thread, exit 0, no warnings,
only standard axioms.

| File | SHA-256 source | SHA-256 check log |
| --- | --- | --- |
| OneSidedSupport.lean | `faeea80e0cf792042c0b682b0e8beb999d5417b10156267490bc02619c5025ab` | `a13504dc990356a5642a66fe46d789d68b3cf69882294898cd1a67a27fdccdcf` |
| BalancedSupportFaces.lean | `cb249ffb0f2158ec5791bb1a69ccab06eed0103fc130fe162ebe39f960362b18` | `15f0d9af11bbbc932e2146cdb56f5e4ed34e5a3d04fc46d61e35fa88a852d1f2` |

## Whole straight-edge recovery

The zero-height alternative is now excluded at every interior anchor
of an actual nontrivial maximal supporting segment, in the normalized
edge chart (0,0) to (0,1). The body need only be compact, convex and
full-dimensional; no polygon or smoothness hypothesis is needed.

Use actual area equality at both endpoints and their midpoint. The
existing exact lifted-fiber equality and shared-edge witness recover
one pair p,q above the original edge, with strictly positive equal
heights and the same two endpoint support directions. For any
interior anchor (0,t), 0<t<1, the centered balanced reading is

    k(t) = (p.2 + q.2 − 2t)/(p.1 + q.1),
    L_t(z) = z.2 − k(t) z.1,
    L_t(p) + L_t(q) = 2t.

Every original point is between the two exact supporting readings.
Each interior reading is a positive affine combination of the two
endpoint readings. Equality at an interior maximum or minimum
therefore gives equality at both endpoints; those readings are
independent, recovering the same p or q uniquely.

There is no alternative balanced slope, even if an alternative pair
uses zero-height points. Increasing the slope reduces the lower
reading strictly at q while the upper reading cannot increase.
Decreasing it increases the upper reading strictly at p while the
lower reading cannot decrease. Neither change preserves the required
sum 2t. Hence every balanced pair at an interior anchor is exactly
the same positive-height pair recovered above.

The slope map is injective. The recovered sites have distinct
support normals at different anchor parameters. Any differentiable
curve in the original body through either site has zero derivative,
because that derivative must vanish under two independent readings.
Thus each genuine straight boundary segment forces two nonsmooth
support sites elsewhere in the body.

[FlatAnchorRecovery.lean](FlatAnchorRecovery.lean) checks the exact
centered support transport, uniqueness of the slope even against
zero-height alternatives, unique face recovery along the entire
interior edge, and the corner obstruction. Seven declarations passed
Lean 4.33.1, trust zero, single thread, exit 0, no warnings,
only standard axioms.

Source SHA-256: `657839f80c02900656f56dd0272fe9ef325d1ec4290a58669f2ecc46087cf805`.
Check log SHA-256: `5620fd5eafed4cc936db97167e9108bfc4757b73c208e44a32269353cc0b2c88`.

## Inverse corner relation and exact original midline sections

The pair p,q recovered from a maximal straight supporting segment
determines the balanced line for each slope k. Its intersection with
the original support line is the anchor

    t(k) = (p.2 + q.2 − k(p.1 + q.1))/2.

This inverts k(t) exactly. The recovered anchor belongs to the
original body if and only if k lies in the closed interval between
the two endpoint slopes. Thus the entire original maximal segment
is recovered from the assigned support-normal interval, including
both endpoints. The entire common normal cone at p,q is not assumed
to be no larger than this interval.

For every such k the line x ↦ (x,t(k)+kx) contains the original
midpoint of p,q. Compactness and convexity recover the complete
feasible set of parameters as a closed interval [0,R], where R is
at least the common height p.1. The point (R,t(k)+kR) is on the
original boundary: interior membership would permit movement to a
larger parameter, contradicting maximality. This recovers the
opposite boundary contact without assuming strict convexity,
without inventing an opposite straight edge, and without accepting
any new point outside the actual body.

At the original recovered corners, each actual one-sided
movement v from p has nonpositive read under every assigned support
normal, and each actual one-sided movement w from q has nonnegative
read. The derivative signs are established on the half-line, not
assumed to be zero at a corner.

[CornerInverse.lean](CornerInverse.lean) checks inverse slope and
original face membership, midpoint recovery, complete compact
midline sections and boundary endpoints, one-sided support
derivative constraints, and the joined result from actual constant
area along a maximal edge. Nine declarations passed Lean 4.33.1,
trust zero, single thread, exit 0, no warnings, only standard axioms.

Source SHA-256: `d84ce4a815a5f23e7e7a1fa0aaccdaf9e3e1052a911a3239acab7018bf0bfc88`.
Check log SHA-256: `84bfc7c406bce5c57f40b78d511e6f4ea4def667aed3af26cf3970eb352a3b3e`.

## The opposite boundary lies beyond the paired chord

Let h=p.1=q.1>0 be the common height recovered from the original
unit-length maximal supporting edge. The two supporting readings
force p.2−q.2≥2. In fact the same supporting strip bounds the
length of *every* parallel chord by d=p.2−q.2.

Suppose the recovered chord were the far support, so every original
point had first coordinate at most h. Then p,q and their midpoint
would all be original boundary sites. Reverse the actual chart:

    f(s,t) = q + s(-1,0) + t(0,d).

The original paired chord becomes the normalized maximal edge.
Constant reflected-hull area transfers through the determinant of
this invertible map. The same shared-fiber equality theorem demands
a new positive-height chord of length at least two in the reversed
chart. But every normalized parallel chord has length at most one,
by the original support strip. This is a contradiction.

Consequently there is an actual original site with first coordinate
greater than h. For every assigned balanced slope, the line through
the paired midpoint extends strictly past it: mix that farther
original site with a point of the original chord, choosing the
positive weight small enough to retain exact membership. The
opposite contact recovered in the previous section therefore has

    R > h,

not just R≥h. Distinct balanced slopes now give distinct opposite
boundary contacts, since two different midpoint lines intersect
only at the shared midpoint. The collapsed opposite-contact branch
is excluded; the locus is not yet proved straight.

[OppositeContactBranch.lean](OppositeContactBranch.lean) checks the
original chord lower bound, the parallel-chord upper bound, actual
boundary membership, the reversed-chart area contradiction,
the explicit convex-mixture extension, strict opposing contact
and injectivity. Seven declarations passed Lean 4.33.1, trust zero,
single thread, exit 0, no warnings, only standard axioms.

Source SHA-256: `3423188ffafc9dde01b9f9d1b4e901ad2b0478de485a108bc849341236b3ff6d`.
Check log SHA-256: `a2cc53c60f52b32da5088200888498f9e1a67fde10ac697bf7bd329321d4ef9d`.

## Regular opposite-contact tangent stationarity

The positive-height requirement is no longer an extra assumption
at a regular contact. Suppose one member of its unique balanced
support pair has zero height in the tangent chart. A zero-height
site other than the anchor makes the contact line an actual
nontrivial maximal face. Compactness recovers both endpoints of
that face, and an invertible chart normalizes it to a unit segment.

The existing shared-edge equality theorem then recovers a
positive-height pair that supplies a balanced supporting direction
at every point of this segment, including its endpoints. The
balanced-slope uniqueness argument applies against the original
pair even when it has zero height. The two directions must agree.
Uniqueness of the original supporting sites then identifies the
recovered positive sites with the original pair, a contradiction.
Thus both heights are positive.

For an arbitrary regular contact r, let L be a nonzero supporting
functional at r and N the actual balanced reading. The derivative
v of the original boundary path satisfies L(v)=0. Because r has the
midpoint reading of two strictly separated support sites under N,
N(v) cannot vanish: otherwise L and N would be proportional, making
the midpoint an extremum of N. Choose an inward direction u with
L(u)<0 and normalize the tangent w=v/N(v). The actual invertible
chart is

    f(s,t) = r+s u+t w.

It has nonnegative transverse height throughout the original body.
The original pair retains its exact balance and unique supporting
sites; the whole original boundary-area hypothesis transports by
the absolute determinant. Reparameterizing the actual boundary
curve gives unit tangent (0,1) in the chart. The recovered positive
heights and the existing tangent stationarity gate force equality
of the two original support readings L(p)=L(q).

For an interior slope of the original flat-edge interval, p,q are
the same unique supporting sites and p.1=q.1 with p.2>q.2. Hence
L annihilates the original vertical direction. The actual nonzero
tangent of the recovered opposite boundary contact is vertical:
its first component is zero. No strict convexity assumption is
used in this argument. No claim is yet made about differentiability
of the entire recovered contact locus.

[TangentPositiveWitness.lean](TangentPositiveWitness.lean) checks
closed-edge balanced recovery, membership on the supporting
boundary, positive heights of the unique pair, and normalized
stationarity. [OppositeRegularTangent.lean](OppositeRegularTangent.lean)
checks the original supporting derivative, the general affine
tangent transfer, and vertical tangent at a regular opposite
contact. Seven declarations passed Lean 4.33.1, trust zero, single
thread, exit 0, no warnings, only standard axioms.

| File | SHA-256 source | SHA-256 check log |
| --- | --- | --- |
| TangentPositiveWitness.lean | `dde9e24c20f20a82965fa165b32282fcddeafb79df74905d7d4ffa7bfe3f2c6a` | `f199900df2038590de6a0ea44e33b1ade4dc4756c2613502b5e852d2780b7e46` |
| OppositeRegularTangent.lean | `8f6f6677cc08da2bb23a079b05ec8ebba508b119cbafbdf0c666318fee5fe46f` | `35b43664e180fa40af7106107d633e68315d592b131e69f12f0300f013ea2b21` |

## Full opposite locus is a straight supporting segment

The paired midpoint m is an interior point of the original body.
The two distinct vertical sites p,q and original sites strictly to
both transverse sides rule out a nonzero supporting normal at m.
This uses convex separation, not a smooth-boundary assumption.

Translate the body by −m and let g(k) be its Minkowski functional
at the direction (1,k). The translated body is a compact convex
neighborhood of zero, so g is strictly positive and Lipschitz.
The original radial boundary contact is exactly

    γ(k) = (m.1 + 1/g(k), m.2 + k/g(k)).

At each differentiable interior assigned slope, this actual
boundary path has nonzero derivative: if the first component of
the derivative is zero, the second is the positive radius. The
verified regular-contact tangent condition therefore gives zero
first-component derivative at every such parameter. Since the
radius is a positive reciprocal, this is equivalent to g′(k)=0.

Lipschitz differentiability almost everywhere and absolute
continuity force one constant value G of g over the full closed
assigned interval, including the endpoint slopes. Thus the
opposite contacts all lie on

    R = m.1 + 1/G > m.1.

Their second coordinates range affinely over an actual nontrivial
straight boundary segment. A supporting normal at its midpoint
must annihilate the vertical direction; the original left edge
fixes its sign. Consequently every original site has first
coordinate at most R. Each balanced line has the exact feasible
interval [0,R] in the original body, not just a point on the
candidate opposite line.

[FullOppositeLocus.lean](FullOppositeLocus.lean) checks supporting
normal recovery, interior midpoint, positive Lipschitz radial
gauge, vanishing derivative, absolute-continuity constancy, and
the full supporting-line and exact-section result. Six declarations
passed Lean 4.33.1, trust zero, single thread, exit 0, no warnings,
only standard axioms.

Source SHA-256: `74bbefef9ee385d426cd676b906a1fb0d1e2dda664c1d757d9af6c84bc4afa1d`.
Check log SHA-256: `dde150cc0e02a0b0b26298dda49da5a0a48518242cee365976ff49ba0b7100cf`.

## Reverse traversal recovers the whole opposite maximal face

The previously recovered far segment is not merely a proper
subsegment of the actual far supporting face. Let a,b be the
longitudinal extrema of that entire face at transverse coordinate
R. Normalize the original face to the reversed chart

    f(s,t) = (R−s, a+(b−a)t).

At the original interior balanced slope, the same original pair
p,q transports to positive-height sites. The reversed constant-area
edge gate supplies its own pair. Balanced-slope uniqueness and
uniqueness of the original supporting contacts identify the two
pairs exactly. Applying the straight-locus theorem in the reversed
chart then recovers the original supporting line at its actual
maximum transverse coordinate R. For every point of the full far
face, the reverse balanced line therefore meets the original
maximal face. Inverting the slope recovers exactly the original
closed slope interval. No extra far-face points remain.

Write h=p.1=q.1, m=(p+q)/2, and λ=(R−h)/h>0. Every original anchor
(0,t), including endpoints, now corresponds to the actual far face
point

    m + λ(m − (0,t)).

The whole far maximal face has length λ times the original unit
edge. The reversal exchanges the correct endpoints. Its length
equals one exactly when R=2h; in that case the transport is
reflection through m, and opposite endpoints sum to p+q. The
verified result is the exact homothety and its equality condition,
not the unproved condition λ=1.

[ReverseMaximalFace.lean](ReverseMaximalFace.lean) checks the exact
far ordinate and slope interval, maximal-face recovery by reverse
traversal, length factor, homothety, equal-length equivalence and
reflection under the halfway condition. Seven declarations passed
Lean 4.33.1, trust zero, single thread, exit 0, no warnings,
only standard axioms.

Source SHA-256: `8ee6d33db25af56c4d2bb4b14ff1cd8333ec2637561a0d0578805e123e260a9b`.
Check log SHA-256: `dbfb1771092da26a27c18294d11276dd6aed9cc66383ca29c4e95976770b625e`.

## The actual equal-area deficit identity

Fix any assigned balanced slope and shear the original corresponding
anchors to (0,0) and (R,0). This affine change has unit area factor
and preserves the original transverse coordinate and longitudinal
slice widths. The paired supporting sites become (h,U) and
(h,−U), with common original height h and chord length d=2U.

The reflected hull about the left anchor is exactly the union of
the central rectangle [−h,h]×[−U,U], the original body portion
at transverse coordinate greater than h, and its reflection. For
a candidate point in the right tail, recover its original convex
mixture of a fixed and a reflected site. Reducing the fixed
coefficient and mixing with the two paired sites gives actual
upper and lower original points at the same transverse coordinate.
Convexity recovers the candidate in the original body. Thus this
is equality of sets, not a width approximation. The three
portions are disjoint and measurable.

Write M_L and M_R for the original body areas on the two sides
of the paired chord, at x<h and x>h respectively. The respective
reflected-hull areas are exactly

    F(left)  = 2(h d + M_R),
    F(right) = 2((R−h)d + M_L).

The second identity follows by reversing the transverse coordinate,
which preserves area and the original fibers. Equal original
boundary readings therefore imply

    h d − M_L = (R−h)d − M_R.

These are the two missing areas in the strips of height d on the
opposite sides of the chord (equivalently the integrals of the
longitudinal width deficits over the two transverse intervals).
The equality is verified for the actual original paired supports
and actual corresponding boundary anchors: the shear is an
invertible affine chart, and its measure-preserving map preserves
each original tail's area. This establishes the exact balance;
it does not by itself equate the two interval lengths.

[WidthDeficitBalance.lean](WidthDeficitBalance.lean) verifies
symmetry of the reflected hull, exact original join witnesses,
vertical segment membership, right-tail recovery, the complete
rectangle-and-tail partition, its area, the reverse-anchor
area, the equal-area deficit equation, and transport from the
original supporting pair. Ten declarations passed Lean 4.33.1,
trust zero, single thread, exit 0, no warnings, only standard axioms.

Source SHA-256: `85fb22fd162edbcd78d15205704c645b34b7973ea7cef2d17479d89c6d2cb838`.
Check log SHA-256: `e7d19732176de106d4a634b5ee2d2df9ceafa444ac3748295cb6e8ef4e0cbfef`.

## The local conditions do not force the halfway height

The exact deficit identity, parallel-face recovery, and balanced
support interval are not sufficient. The following concrete
full-dimensional compact convex polygon passes those conditions.
Use the centered original edge and set

    K = {(x,y) : 0 ≤ x ≤ 3,
                  |2y| ≤ min(1+7x, 9−x, 21−19x/3)}.

It has the original maximal left edge at x=0, y∈[−1/2,1/2],
and maximal right edge at x=3, y∈[−1,1]. The paired points are
p=(1,4), q=(1,−4). Thus h=1, R=3, d=8 and the exact opposite
face factor is two, not one.

For every t∈[−1/2,1/2], the same p,q support the balanced
reading y+t x: its range is [t−4,t+4]. Corresponding original
anchors are (0,t) and (3,−2t), with both entire maximal edges
covered. Their original reflected-hull areas are both exactly 41
for every t, not just at the midpoints. Fubini over the exact
piecewise-linear longitudinal fibers gives the two original tail
areas as 9/2 and 25/2. The two strip deficits are therefore
8−9/2=16−25/2=7/2. This is an actual countermodel to the local
implication, rather than a list of widths without a body.

The polygon is not centrally symmetric: its opposite supporting
edges have unequal lengths. The example does not assert constancy
on its **entire** boundary and is not a counterexample to the
original general Question 1a. It isolates why the local orbit
cannot complete that question by itself.

[LocalDeficitCountermodel.lean](LocalDeficitCountermodel.lean)
checks compact convex full-dimensional membership, exact maximal
faces, the entire balanced support interval, exact actual fiber
integration and tail areas, equal area on the complete pair of
parallel edges, and the failure of central symmetry. Fifteen
listed declarations passed Lean 4.33.1, trust zero, single thread,
exit 0, no warnings, only standard axioms.

Source SHA-256: `8277f1888e6510c5f3094a52fb6bff40e2ebbe98b77d26fe96c973c6a61392f3`.
Check log SHA-256: `93683ed05688f500f5908fb2d021fa8a6566602c096d0e7db3c56262b378e72d`.

## Third anchor: the corner rules out the local countermodel

Move the reflection anchor from either of the two parallel
faces to the original recovered corner p=(1,4). This point is
on the actual frontier (the entire original polygon lies at
y≤4). The reflected hull contains three disjoint longitudinal
bands on the side x>1, with exact areas 14, 11/4 and 9/2.
Every bounding endpoint comes from an original site or its
reflection through p; convexity admits the intervening fibers.
Reflection through p gives three disjoint bands on the other side
and preserves their areas. Thus the original reflected-hull
area at p is at least 85/2, strictly larger than 41.

This is a verified third-anchor obstruction, not a new
counterexample to Question 1a. Equal area along the two faces
does not constrain the remaining corner area enough; an
all-boundary argument must also enforce the corner reading.

[CornerAreaGap.lean](CornerAreaGap.lean) verifies the original
corner membership, affine interpolation, exact band areas,
disjointness, reflection, and the strict area gap. Ten listed
declarations passed Lean 4.33.1, trust zero, single thread,
exit 0, no warnings, only standard axioms.

Source SHA-256: `b036884cfb0f76096c4c8be2d89e317634a27e48c46e21c4bbbd637bc7380e7a`.
Check log SHA-256: `7fa539e0ef8089b0b4cccd2d85291f6b2f8a5a2c73e8404979b58395a9f2c1b6`.

## Next checkpoint

Test whether an analogous corner-hull area gap is forced when
the two original maximal parallel faces have unequal lengths
in the general paired-edge chart. Use recovered original
members and area, not the coordinates of this one polygon.
The strict polygon and regular smooth cases are separate
from the unresolved general nonsmooth and higher-dimensional
Question 1a.
