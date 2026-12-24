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

## Next checkpoint

Allow directions independent of the polygon's edges. Use the exact integer strip/chart and residue constraints to test whether a primitive lattice direction can always be selected with a determinant budget of twice the polygon's area. The general bound remains 2≤α≤4.
