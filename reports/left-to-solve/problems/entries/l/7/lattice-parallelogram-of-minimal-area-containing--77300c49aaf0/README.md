# Lattice parallelogram of minimal area containing convex lattice polygon

## Original question

Find the least universal constant α such that every full-dimensional convex lattice polygon F is contained in a lattice parallelogram P with area(P)≤α·area(F). The original author describes an upper bound of 4 using a diameter segment and extreme vertices.

- [Original source](https://mathoverflow.net/questions/209824)
- [Catalog statement and evidence](https://lefttosolve.com/p/mo-209824)
- [Pinned Lean statement](https://github.com/lefttosolve2/open-math-agents/blob/3211839da681b6e2eb741bb15065194e640d95f4/statements/mo-209824.lean)

## Affine shape

Reviewed against the original statement.
**Shape:** Affine containment and determinant-area ratio with lattice witnesses.

For P=o+[0,1]u+[0,1]v the locked sides are u and v; determinant magnitude is its area. Under one invertible affine chart, both areas scale by the same positive determinant, containment is preserved and lattice vertices must travel with their lattice. A different lattice changes the admissible enclosure.

## Current checkpoint

### Existing lower bound, not the optimum

The [pinned statement](https://github.com/lefttosolve2/open-math-agents/blob/3211839da681b6e2eb741bb15065194e640d95f4/statements/mo-209824.lean), blob 4786d06619de9786e72971312e4f81e005c76b76, expressly formalizes only necessity of α≥2. It uses the convex hull of a finite set of integer-coordinate points, with nonempty interior, and translates of the closed two-coefficient unit square for lattice parallelograms. Area is the real value of Lebesgue volume. The [landed proof](https://github.com/lefttosolve2/open-math-agents/blob/3211839da681b6e2eb741bb15065194e640d95f4/proofs/mo-209824.lean), blob f67834181cb7c1affaff2f71b91156b088769edc, uses the unit lattice triangle: its area is at most 1/2, any lattice parallelogram containing its three noncollinear vertices has nonzero integer determinant and area at least 1. Thus α≥2.

The original proof body was independently replayed in Lean 4.33.1 at trust level zero, with the imports narrowed and the unproved statement theorem replaced by its identical proposition. The endpoint OMA.solution uses only propext, Classical.choice and Quot.sound, not the unfinished theorem. The replay used the original pinned bytes; the warnings were deprecation and lint warnings in the existing proof, not proof failures. Credit stays with [@bigdegenenergy, PR 244204](https://github.com/lefttosolve2/open-math-agents/pull/244204). This establishes a lower bound, not an enclosure of ratio 2 for every polygon.

### Exact affine readings

[LatticeParallelogramAffine.lean](LatticeParallelogramAffine.lean) checks 14 declarations in Lean 4.33.1 at trust level zero with standard axioms. It verifies real Lebesgue area under a common affine image, exact containment recovery under injectivity, and preservation of the complete area-ratio inequality under nonzero determinant. It identifies the parallelogram with the affine image of the unit square, gives its exact area |det(u,v)|, and proves positive lattice area is an integer at least 1. For nonzero det(u,v), the two determinant coordinates

    s = det(x−o,v)/det(u,v),   t = det(u,x−o)/det(u,v)

recover x exactly; membership is equivalent to both s and t lying in [0,1]. The temporary pinned-source replay also checks that the catalog's area of every lattice parallelogram is exactly the same integer determinant magnitude.

The coordinate-axis rectangle shortcut from the original discussion is insufficient. The triangle with vertices (0,0),(3,4),(2,3) is an integer determinant-one image of the unit triangle, so its area is at most 1/2. Its axis-aligned bounding rectangle has area 12, since the extreme vertices force its full coordinate ranges. The temporary replay checks the original convex hull of those vertices, containment in that box, its area bound and the inequality failing at factor 2. This is not a counterexample to a better oriented lattice parallelogram: the two triangle edges furnish a parallelogram of area 1. Replay SHA-256 96a7a68c2ba25090efc9ec7b67c18a49b1558a3355ebc55a2ec87c892afc9957; all seven replay declarations standard axioms.

### Diameter construction: factor four

[LatticeParallelogramUpper.lean](LatticeParallelogramUpper.lean) checks 21 declarations in Lean 4.33.1 at trust level zero, using only standard axioms. Let A,B be diameter endpoints, and C,D the extreme vertices measured perpendicular to B−A. In the affine chart with A=0, B=(1,0), the two distance inequalities force the horizontal coordinate into [0,1]. The chart has nonzero determinant and recovers the original point exactly.

With c,d the chart readings of C,D, the enclosing parallelogram has origin c−(1,0), horizontal side 2(1,0), and other side d−c. For every point in the strip, its vertical coefficient is t=(y−c_y)/(d_y−c_y). The interpolated horizontal position m=(1−t)c_x+t d_x lies in [0,1]; s=(x−m+1)/2 therefore lies in [0,1]. Both are exact membership witnesses.

The parallelogram has area 2(d_y−c_y). The two triangles on the common diameter are contained in the convex polygon and have intersection of Lebesgue measure zero. Their exact areas are established from the unit square split into two reflected triangles and determinant transport, including degenerate triangles. Their combined area is (d_y−c_y)/2. Lean concludes area(P)≤4·area(F) under these chart and extreme-vertex hypotheses. When transported back to the original chart, the sides are 2(B−A), D−C and the origin is C−(B−A); these are integer lattice parameters when A,B,C,D are lattice vertices.

### Universal factor-four bound

[LatticeParallelogramFinite.lean](LatticeParallelogramFinite.lean) checks 15 further declarations in Lean 4.33.1 at trust level zero, with no unresolved proof obligations and only standard axioms. For any finite input set of lattice points whose convex hull has nonempty interior:

- Maximizing squared distance over all original vertex pairs selects a nonzero diameter.
- Minimizing and maximizing height over those same vertices selects C and D. The convex hull of the chart readings lies in the closed rectangular strip; affine transport commutes with taking the convex hull.
- Positive original volume rules out zero height; compactness supplies finite chart volume.
- The checked factor-four enclosure transports back to integer origin and integer side vectors. The enclosing parallelogram is nondegenerate, since a zero determinant would force the original polygon to have zero volume.

The theorem `universal_lattice_factor_four_nondegenerate` therefore establishes α≤4 for the original full-dimensional finite lattice-hull hypothesis, using exact containment and Lebesgue area. Combined with the independently replayed catalog necessity α≥2, this gives the rigorous interval 2≤α≤4. It formalizes the upper bound stated in the original question, not a new sharp value.

### Sharp bound for triangles and cyclic quadrilaterals

[LatticeParallelogramSmall.lean](LatticeParallelogramSmall.lean) checks 31 further declarations in Lean 4.33.1 at trust level zero, with only standard axioms and no warnings. For a triangle, starting at any vertex and using its other two vertices as side endpoints constructs a lattice parallelogram of exactly twice the triangle's area. Conversely, any enclosing parallelogram has at least twice the triangle's area: the determinant of any three points of the unit square has magnitude at most one, proved by ordering their horizontal coordinates and checking all six orders. The inequality transports back using the existing determinant formula. The ratio 2 is thus optimal for every nondegenerate triangle, even among real parallelograms.

For cyclic quadrilateral A,B,C,D, set C=A+s(B−A)+t(D−A) with s,t≥0 and s+t≥1. These are the exact affine turn inequalities for the cyclic convex configuration in the nondegenerate chart at A; either orientation is allowed. Partition the chart by whether s≤1 and t≤1:

- Both at most 1: use the corner A.
- Both at least 1: use C, with coefficients s/(s+t−1) and t/(s+t−1) for A.
- s≥1, t≤1: use D, with coefficients (s+t−1)/s and 1/s for B.
- s≤1, t≥1: use B, with coefficients (s+t−1)/t and 1/t for D.

Every coefficient lies in the unit interval. The chosen corner and side endpoints are original lattice vertices, so the origin and both side vectors are integer. The resulting parallelogram contains the entire convex hull; its area is twice the area of an original triangle contained in that hull and hence at most twice the quadrilateral's area. The theorem `cyclic_lattice_quad_factor_two` supplies the enclosure directly from the oriented determinant inequalities, not from a parallelogram assumption. These results do not settle polygons with more vertices.

### Finite exact enclosure search

[LatticeParallelogramSearch.lean](LatticeParallelogramSearch.lean) checks 23 further declarations in Lean 4.33.1 at trust level zero, with only standard axioms and no warnings. Fix three noncollinear original points A,B,C, and write e=B−A, f=C−A. If an enclosing parallelogram has side vectors u,v and determinant magnitude at most K, every original displacement has coefficient differences in [−1,1]. Thus each determinant against u or v is bounded by K. For either side w and either coordinate i,

    |w_i| ≤ M_i = K (|e_i|+|f_i|) / |det(e,f)|.

The original point A then bounds the origin by |o_i|≤|A_i|+2M_i. These bounds yield a genuinely finite set of integer origin/side candidates, not a heuristic search radius. Reversing either side or swapping both sides preserves the exact same parallelogram.

With positive integer D=det(u,v), membership of a lattice point x is equivalent to both integer determinant numerators det(x−o,v), det(u,x−o) lying in [0,D]. For fixed sides, an integer origin exists exactly when its two determinant readings q,r satisfy all vertex intervals and D divides both coordinates of qu+rv. Lean verifies both directions, including recovery of the original integer origin and extension from vertices to the convex hull.

The reproducible [integer search](lattice_search.py) tested all distinct convex hulls with at least five extreme vertices formed from subsets of the 4×4 integer grid, plus seeded larger random hulls. There were 1,165 grid hulls and 866 additional random hulls, with five to ten extreme vertices. All 2,031 had explicit enclosures with determinant at most twice the polygon's area; 1,913 used their coordinate bounding box and 118 required the determinant search. This is computational evidence, not a universal theorem. The [exact witnesses](lattice-search-results.json.gz) store every original vertex, doubled area and enclosing origin/side vectors (uncompressed SHA-256 33c9ada1ddf55cca86100bb8ed1574a457438b412b37d7620bc376816dac83db). A non-axis-aligned pentagon from the batch has a separate Lean proof of containment and the factor-two inequality using a contained triangle of determinant magnitude 146.

### Primitive directions and integer corners

[LatticeParallelogramSupport.lean](LatticeParallelogramSupport.lean) checks ten declarations at Lean trust level zero. A primitive lattice direction d with an integer complement w satisfying det(d,w)=1 gives the exact chart (det(p,w), det(d,p)); both inverse compositions and determinant preservation are proved. In this chart, an enclosure with origin (a,b), sides (m,0) and (k,H), m,H>0, contains p exactly when

    b ≤ p_y ≤ b+H,
    H a ≤ H p_x − k(p_y−b) ≤ H(a+m).

The enclosure has area mH. Checking these inequalities at the original vertices is equivalent to containing their convex hull.

The [support-direction test](support_direction_search.py) examines the convex hexagon with cyclic vertices (−5,5), (−2,−3), (−1,−4), (1,−3), (5,2), (2,3). Its doubled area by the shoelace calculation is 90. The proved general side bound, applied to the original triangle (−5,5), (−1,−4), (5,2), bounds both integer side coordinates by 16 and 13. The exact finite enumeration allows either side to be parallel to an original edge (swap sides and reverse orientation if necessary). Only six oriented side pairs survive the determinant-interval test. Lean independently rules out an integer origin for each of those six pairs. The enumeration and shoelace computation are separate computational evidence, not independently formalized in Lean.

An enclosure with origin (6,−6), sides (0,8) and (−11,3) has area 88, and Lean checks its exact convex-hull containment and area. Neither side is parallel to an original edge. Thus the integer-corner condition obstructs the proposed restriction to support directions, not the general factor-two claim.

### Unrestricted primitive-direction reduction

[LatticeParallelogramDirection.lean](LatticeParallelogramDirection.lean) checks fourteen declarations. Every nondegenerate integer enclosure can be oriented with positive determinant and written in a unimodular chart determined by a primitive direction d and its Bézout complement w. Lean proves the existence of this chart for every nonzero integer first side, exact membership in both directions, and preservation of determinant. The original side bound from the independent triangle also bounds each coordinate of d, since the first side is a positive integer multiple of d. No edge-alignment hypothesis remains.

Fix a chart, a lower row b, positive height H and integer shear k. Write L and U for the attained minimum and maximum of H p_x − k(p_y−b) over the original chart vertices. The horizontal integer origin and minimum positive width are determined exactly:

    a = floor(L/H),
    m = max(1, ceil(U/H) − floor(L/H)).

Lean checks that an integer enclosure with a fixed positive width exists exactly when this minimum is no larger than that width. Its least area budget is mH. A pair p,q with q_y>p_y bounds the remaining shear by |k|(q_y−p_y) ≤ K+H|q_x−p_x|. The vertical bounds are q_y−p_y ≤ H ≤ K, q_y−H ≤ b ≤ p_y. These preserve integer corners rather than round an enclosing real parallelogram.

The [bounded primitive-strip test](primitive_strip_search.py) uses the original triangle coordinate bounds for both d and the second side, runs all candidate lower rows, and applies the exact floor/ceiling formula. At the doubled-area budgets 90 and 150 the hexagon and previous pentagon admit 20 and 6 undirected primitive directions, respectively. The computational minima are 81 and 146. The improved hexagon enclosure is o=(−5,5), u=(3,−9), v=(9,0); Lean independently verifies its containment and area 81. The enumeration and optimality of these numerical minima are computational evidence, not Lean theorems.

### Original chord area and exact residue cost

[LatticeParallelogramSection.lean](LatticeParallelogramSection.lean) checks fourteen declarations. Choose original lattice vertices A=(a,b) and B=(a+k,b+H) on the lowest and highest rows of the chart. With residual r(p)=H p_x−k(p_y−b), let L and U be its attained extremes. The triangles formed by A,B and the two extremal vertices lie on opposite sides of the original chord. Their intersection has measure zero. Hence Lean verifies

    U−L ≤ 2 area(F).

The exact excess of the least integer enclosure over this determinant width is two residues:

    mH = U−L + (L mod H) + ((−U) mod H),

where H>0 and L<U. Each residue lies in [0,H−1]. The resulting integer parallelogram has area at most 2 area(F)+2(H−1), and the factor-two bound for this particular strip is equivalent to the original geometric slack 2 area(F)−(U−L) covering the residue sum. If both residual extremes are divisible by H, the factor-two inequality holds automatically. The height-one case follows directly. These are verified sufficient conditions and an exact fixed-strip criterion, not a proof that a suitable direction exists for every polygon.

The [tight-height original-chord test](chord_section_search.py) repeats the 2,031 previously examined hulls. All 2,031 admit a qualifying primitive chart with their original extreme-row chord as shear. Restricting the first side to a direction parallel to a difference between two original extreme vertices instead succeeds on 2,026 hulls and fails on five, including the earlier pentagon. The unrestricted chord construction succeeds for those five; for example, that pentagon uses primitive direction (1,−1), height 30, width 5 and residue cost 4. These counts and polygon areas are computational evidence; the Lean theorems certify the general chord-area and residue identities without establishing this sample's search completeness inside Lean.

### Determinant-one basis reduction and the five missing directions

[LatticeParallelogramBasis.lean](LatticeParallelogramBasis.lean) checks 25 declarations. For a primitive vertex-pair direction d and a Bézout complement w with det(d,w)=1, every complement with that determinant is uniquely recovered as w+t d for an integer t. The original determinant readings become A+tB, where A=det(w,p−q) and B=det(d,p−q). Every feasible height at budget K necessarily satisfies |A+tB|≤K for every original displacement. For B>0 its exact parameter interval is

    ceil((-K−A)/B) ≤ t ≤ floor((K−A)/B).

For B<0 the sign reverses, and B=0 is an independent gate. Lean checks the interval equivalences and the fact that every intermediate integer between two accepted height-gate parameters passes. It also checks discrete convexity of the maximum absolute displacement reading (lattice width), so a width minimum along each complement family can be located by discrete-convex bisection. The width minimum alone is not sufficient for the residue gate.

The [basis-direction test](basis_direction_search.py) uses only determinant-one complement families of original vertex-pair directions. Intersect the exact height intervals, bisect to their first width minimum and test the neighborhood t−2 through t+2 with the original chord residue test. All five previous failures now pass, with offsets from a width minimizer 2,0,0,0,1. Lean independently verifies the full convex-hull containment and exact areas of the five recovered parallelograms:

| Original doubled area (computed) | Enclosure area (Lean) | Offset magnitude (computed) |
| ---: | ---: | ---: |
| 150 | 150 | 2 |
| 386 | 342 | 0 |
| 237 | 208 | 0 |
| 234 | 221 | 0 |
| 138 | 130 | 1 |

For the first pentagon, the family d=(1,0), w=(0,1) has smallest possible height 11 at t=1; Lean proves no height ≤10 in that family. Its exact chart and failed tight-chord budget 150 are checked: the minimum integer strip area at that chord is 165. At t=0 the observed chord area is 154; at t=−1 the recovered enclosure has area 150. This identifies the distinction between width reduction and the residue gate rather than treating the narrower chart as a successful enclosure.

The interval and convexity proofs are general. The ±2 neighborhood is a tested selection rule, not a universal completeness theorem. The five original polygons were recovered without traversing the unrestricted two-dimensional direction box.

### Counterexample to original-extreme-chord selection

[LatticeParallelogramCounterexample.lean](LatticeParallelogramCounterexample.lean) separates the original question from a stronger restriction introduced during the search. The [deterministic stress test](tight_chord_counterexample.py) found a new convex hexagon at the 2,961st nondegenerate trial (19 vertex-pair failures):

    (−5,−1), (−2,−2), (3,−3), (0,2), (−2,5), (−4,2).

The shoelace computation gives doubled area 60. Neither the two-step basis selection nor the unrestricted primitive-direction search using an actual extreme-row chord for shear succeeds.

The exclusion is also independent of the computational direction search. Lean expresses the original-chord requirement via the original determinant readings. For the endpoints A,B and a candidate primitive direction d, the height is H=det(d,B−A), and the chord residual relative to A is −det(B−A,p−A), independent of the choice of Bézout complement. The original row constraints force every vertex reading to lie between zero and H, and the residual extrema imply a minimum integer width. Lean checks all fifteen unordered vertex pairs (reversal is proved separately); same-site chords have zero height. Nine pairs cannot span opposite extreme rows with positive height, and for the six remaining pairs an explicit lower bound on H plus the exact integer-width inequalities rules out every budget Hm≤60. There is no primitive-direction enumeration inside this exclusion proof.

Lean also bounds the actual polygon area above by 30 using a cover by four original fan triangles. Therefore no tight-height chart whose shear is the actual extreme-row chord reaches twice the original polygon area. This is a counterexample to the chord-restricted construction itself, not merely to the two-step rule.

The original question is not refuted. Lean independently verifies the unrestricted enclosure with origin (−8,5), sides (4,−8) and (7,0), area 56, and proves 56≤2 area(F) from two original opposite-side triangles. The bounded unrestricted integer search also gives numerical minimum 56 (computational evidence). In the unimodular chart d=(1,−2), w=(0,1), the extreme original chord runs from (−5,−11) to (3,3), giving height 14 and shear 8. The verified enclosure has chart origin (−8,−11), sides (4,0) and (7,14): the height is unchanged and the shear is 7, one integer step away from the original chord. The actual original points remain inside; only the chosen enclosing strip changes.

### Free shear at fixed height

[LatticeParallelogramShear.lean](LatticeParallelogramShear.lean) checks eighteen declarations. Fix positive integer height H and width m, with lower row b and lower horizontal origin a. For a vertex p=(x,y) above the lower row, set z=y−b>0. Its exact shear interval is

    ceil(H(x−a−m)/z) ≤ k ≤ floor(H(x−a)/z).

On the lower row the independent gate is a≤x≤a+m. With lower-row extrema l,u, every admissible integer origin is in [u−m,l]. For each such origin, the shear range is the intersection of all positive-row intervals; Lean verifies both directions, including attainment of the interval endpoints and the absence of holes within the fixed-origin shear range. At fixed height and integer area budget K≥H, it suffices to test width floor(K/H), since increasing width cannot lose any original vertex.

Equivalently let c=a+k be the upper horizontal origin. The exact condition is

    H(x−m) ≤ (H−z)a+zc ≤ Hx.

This is an integer linear feasibility gate on the two original row origins. If A,B are actual extreme-row points, every successful shear satisfies |k−(B_x−A_x)|≤floor(K/H). The original chord remains a reference for the adjustment, rather than a constraint. Changing the determinant-one complement merely changes coordinates by an integer shear; Lean checks that strip membership transports with its adjusted origin and shear.

For the previous counterexample hexagon's chart d=(1,−2), w=(0,1), H=14, b=−11, m=4 and origin a=−8, Lean proves the exact shear interval is the singleton {7}. The extreme original chord's shear 8 therefore fails, while the released shear succeeds.

The [free-shear interval test](free_shear_search.py) succeeds for all 2,031 earlier hulls using only directions from original vertex differences, and fixes the previous chord counterexample. A separate deterministic 10,000-trial stress test found 26 failures of the vertex-pair direction restriction; every one had an admissible unrestricted tight-height chart. The first failure (trial 1,243) is the pentagon (−3,0), (4,1), (5,3), (5,5), (3,4), with computed doubled area 31. Lean checks that all ten listed original-pair charts fail the tight-height budget 31 even with free shear; the list of directions is computationally generated. The unrestricted direction d=(6,5), complement w=(1,1), has tight height 29, with enclosure origin (4,1), sides (6,5) and (−7,−1). Lean independently checks original convex-hull containment, tight height and the factor-two area inequality, using two original triangles to lower-bound doubled area by 29. Thus the new failure concerns the vertex-pair direction restriction, not tight height itself.

### Exact unrestricted endpoint reduction

[LatticeParallelogramEndpoint.lean](LatticeParallelogramEndpoint.lean) gives the final equivalence. Choose a primitive integer direction d and its canonical Bézout complement w(d), with determinant one. For a real area budget R set K=⌊R⌋, since the area of any nondegenerate lattice parallelogram is a positive integer. Every full-dimensional original hull has an enclosing lattice parallelogram at budget R if and only if there exist integers a,c,b,H with 0<H≤K and a primitive direction d such that every original vertex, read as (x,y)=chart_d(p), satisfies

    b ≤ y ≤ b+H,
    H(x−⌊K/H⌋) ≤ (H−(y−b))a+(y−b)c ≤ Hx.

The lower and upper row origins a,c are independent integers. The recovered original enclosure is the inverse canonical lattice chart of origin (a,b), sides (⌊K/H⌋,0) and (c−a,H). Lean proves both implications, including orientation normalization, determinant budget, exact original containment, canonical complement recovery, and recovery of a bounded direction from three original noncollinear anchors. The entire set of directions satisfying the endpoint gate is finite under these anchor hypotheses. Neither a vertex-pair direction, original chord, nor a minimum possible chart height is required by this equivalence.

## Status at the original scope

- The catalog's lower bound 2 and the original author's upper bound 4 are verified.
- Exact ratio 2 for triangles and a sufficient factor-two construction for every cyclic convex quadrilateral are verified.
- The unrestricted integer-direction and endpoint reductions preserve the original lattice and area budget in both directions.
- The edge-aligned, original-chord, and vertex-pair shortcuts are not complete. The unrestricted tight-height construction survived the reported 10,000 computational trials; this is not a universal theorem.
- The general sufficient direction-selection theorem is still missing. At K=⌊2 area(F)⌋ the verified endpoint gate is equivalent to, not a proof of, the universal factor-two claim.

The exact optimum remains open in the interval 2≤α≤4. Park this lane at the verified boundary; no claim of a new solution or external submission.
