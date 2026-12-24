# Voronoi's conjecture on parallelohedra

## Original question

Does each full-dimensional convex polytope that tiles Euclidean space by lattice translations admit an affine bijection onto the Dirichlet–Voronoi cell of some lattice?

- [Original source](https://en.wikipedia.org/wiki/parallelohedron)
- [Catalog statement and evidence](https://lefttosolve.com/p/wp-in-parallelohedron)
- [Pinned Lean statement](https://github.com/lefttosolve2/open-math-agents/blob/3211839da681b6e2eb741bb15065194e640d95f4/statements/wp-in-parallelohedron.lean)

[Related listing of this original question](../../c/voronoi-s-conjecture-on-translational-tilings-by--c40ee944dad1/README.md).

## Affine shape

Reviewed against the original statement.
**Shape:** Affine changes of coordinates.

[Existing shape notes or Lean work](../../../../../PROBLEMS.md).

## Current checkpoint

[McMullen (1980)](https://doi.org/10.1112/S0025579300010007), acknowledging Venkov (1954), proves that a convex translational tile admits a lattice tiling. This is an existence statement about the same tile, not a statement that an arbitrary supplied translation set is itself a lattice. [Garber and Magazinov (2025)](https://doi.org/10.1007/s00222-025-01325-0) complete dimension five. The general dimension-six-and-higher conjecture remains open.

### Two catalog encodings

- The [lattice entry](https://lefttosolve.com/p/wp-in-parallelohedron) supplies a basis and coverage witnesses x−v ∈ P. It requires disjoint translated interiors for distinct lattice vectors.
- The [general entry](https://lefttosolve.com/p/wp-voronoi-diagram) instead supplies some translation set T, a union covering the space, and disjoint interiors of the translated tiles. Both conclusions are the same affine bijection onto a Euclidean Voronoi cell.
- The catalog's [general reduction](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/wp-voronoi-diagram.R1.lean) separates dimension 0 and 1, then H1 (Venkov–McMullen retiling of the same tile) and H2 (lattice Voronoi). The board marks H1 proved; the [landed H1 source](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/wp-voronoi-diagram.R1.H1.lean), blob 833aa39d37f48cdb873f8c1b82c6e0e1283ef4e1, is an explicit geometric proof ending at H1. It has not been independently rebuilt here. The lattice entry's [reduction](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/wp-in-parallelohedron.R1.lean) separates 0 and 1, 2 through 5 (known in literature, not all formalized there), and dimension at least 6.

### Checked correspondence

[VoronoiTilingCorrespondence.lean](VoronoiTilingCorrespondence.lean) checks eleven declarations in Lean 4.33.1 at trust level zero with standard Lean axioms: the exact coverage equivalence, translation of interiors, common-shift normalization of the translation addresses, and both transfers of the original conjectures. A lattice tiling is a general translation tiling without any extra hypothesis. The reverse transfer takes the precisely stated retiling theorem H1 as an explicit input, preserving the original finite hull and interior while allowing a new lattice of translation addresses. The common conclusion retains the affine bijection and the lattice basis. In dimensions ≥ 6 the two open goals are therefore equivalent under this bridge; there is one mathematical problem, not two.

### Checked metric recovery

Let A be an affine equivalence with linear part L, and let c = A⁻¹(0). The original displacement b−a is read as L(b−a); the center is carried to zero. The symmetric form Q(x,y) = ⟨Lx,Ly⟩ is positive definite, since L is invertible. For every original lattice displacement v, the exact comparison is

    ‖A(x)‖ ≤ ‖A(x) − L(v)‖  ⇔  2 Q(x−c,v) ≤ Q(v,v).

[VoronoiMetricPullback.lean](VoronoiMetricPullback.lean) checks 21 declarations at trust level zero, with standard Lean axioms. The lattice basis maps in both directions, and the entire set of original metric inequalities is equivalent to the image being a Euclidean Voronoi cell. This is an existential equivalence: a suitable invertible L, center and basis must actually be found. It does not assert that the given tiling lattice automatically supplies that metric. Every tested displacement gives a bisector hyperplane through c+v/2, whether or not that hyperplane meets the cell in a facet; differences of two bisector points are Q-orthogonal to v.

For a candidate facet normal p (a linear functional), the positive scaling condition Q(y,v)=s p(y) for every y implies the exact unscaled halfspace 2p(x−c)≤p(v). Two such conditions, for v and w, must satisfy s p(w)=t q(v) by symmetry. This is the checked local compatibility gate, related to the [Deza–Grishukhin facet-vector criterion](https://doi.org/10.1112/S0025579300015461). The general existence of a compatible positive-definite form for every original parallelohedron is not established.

### Closed facet-normal walks

For original displacements vᵢ and oriented normals pᵢ, put Mᵢⱼ = pᵢ(vⱼ). The same form must satisfy sᵢMᵢⱼ = sⱼMⱼᵢ with each sᵢ > 0. A zero in one direction requires a zero in the other. Every nonzero connection gives the exact positive ratio sⱼ/sᵢ = Mᵢⱼ/Mⱼᵢ; following successive connections multiplies those ratios and every closed walk must return to 1.

[VoronoiFacetCycles.lean](VoronoiFacetCycles.lean) checks 19 declarations in Lean 4.33.1 at trust level zero, with standard axioms. It proves the converse as well: symmetric zeros, positive edge ratios and unit products on all closed finite walks are necessary and sufficient for positive reciprocal scalars. In each connected component a chosen root has scale 1. Reverse walks invert the product; the closed-walk test makes any two paths with the same ends agree. The recovered scalar is therefore independent of path, and any other positive solution differs by a single common multiplier in each component. Zero pairings contribute no constraint; a nonunit triangle product excludes any compatible scaling. The proof uses classical choice for the component roots and paths and does not claim a computational enumeration.

This is an exact scalar criterion for supplied facet data, not a proof that all parallelohedra meet it. The geometric implication of the belt structure and positive definiteness of a single common form remain separate.

### One symmetric form on the original space

Fix reciprocal normalized normals nᵢ = sᵢpᵢ and the original spanning displacement vectors vᵢ. For any finite real coefficients aᵢ, the vector reading is Σᵢ aᵢvᵢ and the normal reading is Σᵢ aᵢnᵢ. Evaluating the latter on vⱼ gives nⱼ(Σᵢ aᵢvᵢ), by reciprocity. A zero displacement therefore gives the zero functional, since the vⱼ span the space. Two coefficient readings of the same original displacement must recover the same normal.

[VoronoiSymmetricForm.lean](VoronoiSymmetricForm.lean) checks 18 declarations in Lean 4.33.1 at trust level zero with standard axioms. It descends the normal map through the exact kernel of the displacement map; the quotient is linearly equivalent to the original ambient space by spanning. The resulting bilinear form Q is symmetric and unique for the fixed reciprocal scalings, and Q(vᵢ,y)=nᵢ(y) exactly on every original facet. Conversely, a symmetric form satisfying those equalities forces reciprocity. This is a necessary-and-sufficient criterion for a symmetric form, not necessarily a metric.

The exact remaining positivity test is, for every coefficient reading whose displacement is nonzero,

    Σᵢ Σⱼ aᵢaⱼ nᵢ(vⱼ) > 0.

The same file checks that this condition is equivalent to Q(x,x)>0 for every nonzero x in the original space. Positive diagonal readings alone do not suffice: the symmetric matrix with rows (1,2) and (2,1) has diagonal 1 and reciprocal off-diagonal entries 2, but evaluates (1,−1) to −2. This is an algebraic obstruction, not a counterexample to the parallelohedron conjecture.

### Positive metric from original facet moments

Take a centrally symmetric, full-dimensional, face-to-face translational tile P, centered at zero. Index **all oriented facets**, let vᵢ be the adjacent center displacement, pᵢ its outward unit-normal functional, Aᵢ its (d−1)-dimensional area, and U the d-dimensional volume of P. Reflection y ↦ vᵢ−y interchanges P and P+vᵢ, preserving their common facet. The facet centroid is therefore vᵢ/2. Applying the polytope divergence theorem coordinatewise to the vector field y ↦ yⱼx for a fixed displacement x gives

    Σᵢ pᵢ(x) (Aᵢ/2) vᵢ = U x.

This also has a finite affine derivation: subtract the origin reading from simplex barycentric coordinates; on a d-simplex of volume Uₜ, the outward area covector of the facet opposite vertex aᵢ is −d Uₜ times the linear barycentric coordinate, and the opposite facet centroid is (Σⱼaⱼ−aᵢ)/d. Each local boundary moment is Uₜx. Oriented interior faces cancel in pairs and outer pieces regroup by their original facets. Positive facet areas and positive volume give weights wᵢ=Aᵢ/(2U), with x=Σᵢ wᵢpᵢ(x)vᵢ.

[VoronoiFacetMoment.lean](VoronoiFacetMoment.lean) checks 12 declarations at trust level zero with standard Lean axioms: the barycentric difference identities, local simplex moment, reflection preserving mass and recovering the half-displacement moment, cancellation of opposed internal readings, assembly, and positive normalization. The code takes the actual simplex barycentric representations, oriented face partition, masses and reflection correspondences as explicit inputs; it does not formalize the existence of a triangulation, geometric area/volume measure, or the polytope divergence theorem. The classical geometric argument above identifies the precise certificates required; the local finite identities and their assembly are checked.

Given the already recovered form and positive reciprocal scales sᵢ, the resulting energy identity is

    Q(x,x) = Σᵢ wᵢ sᵢ pᵢ(x)².

At nonzero x, at least one pᵢ(x) is nonzero, since the facet identity reconstructs x. All weights and scales are positive, so Q(x,x)>0. This closes the algebraic positive-definiteness gate given the boundary-moment witness, not the general Voronoi conjecture: the geometric compatibility of reciprocal scales still needs to be established. See the [facet-vector criterion](https://doi.org/10.1112/S0025579300015461).

### Complete tile recovery from neighboring facets

The original score at a center a is D(x,a)=Q(x−a,x−a). For adjacent centers a,b, the difference of scores is exactly

    D(x,a)−D(x,b) = 2 Q(x−a,b−a) − Q(b−a,b−a).

A positive scaled normal identifies the zero set with the original shared facet hyperplane. Follow a generic segment from an interior observation x into the target lattice tile centered at v. At each crossed facet, the score difference is an affine function of the segment parameter. It is zero at the crossing and nonnegative immediately afterwards. Since the crossing lies forward from x, its value at x is nonpositive. Thus D(x,a)≤D(x,b) for every successive pair, even if the centers themselves make a nonstraight walk. Composing the comparisons gives D(x,0)≤D(x,v).

[VoronoiTileRecovery.lean](VoronoiTileRecovery.lean) checks 15 declarations at trust level zero with standard Lean axioms. It verifies the exact score difference, normal test, affine parameter reading and earlier-side inequality, admission of actual normal-crossing witnesses, and composition of distance inequalities through an inductive walk of the original centers. It includes a separate exact boundary argument: contracting a closed-tile observation toward the origin makes every nonzero facet inequality strict by positive definiteness; all contracted score comparisons imply the original endpoint comparison by a scalar inequality. The lattice-cell condition and closed intersection of facet halfspaces are therefore equal under the supplied path witnesses and original facet inclusion in the lattice.

For a face-to-face locally finite tiling, the geometric source of the witnesses is a segment from the interior of P to an interior point of the target tile, chosen to avoid intersections of codimension at least two. The Lean proof takes such actual oriented crossing paths as explicit hypotheses; it does not formalize their geometric existence. The reverse inclusion uses only that every facet displacement is a lattice address.

## Remaining gate (parked)

The stated affine-Voronoi reductions, scalar cycle criterion, symmetric form recovery, positivity via positive boundary moments and full tile recovery are now separated and checked under their explicit inputs. The general dimension-six-and-higher conjecture remains open. The nontrivial unresolved obligation is to obtain compatible positive facet-normal scalings from the original belt geometry; the geometric retiling, boundary-moment and crossing-path certificates are also not independently formalized here. Do not mark the conjecture solved or repeat the downstream algebra. Resume at the actual missing geometric input when there is new evidence.
