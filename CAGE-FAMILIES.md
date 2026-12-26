# Cage models by affine operation

A cage is not identified by its carbon count. Start with its original sites and
incidence, identify what moves and what stays fixed, then retain the information
needed to recover that movement. The same operation can occur in cages with very
different sizes or chemistry.

[Midpoint audit](proofs/MIDPOINTS.md): carry interpolation, recovery and incidence between cages without treating distinct physical realizations as the same theorem.

## 1. What is fixed

For two original sites A and B in a common affine carrier, lock

$$B-A=r.$$

A common translation leaves $r$ fixed. For an affine reading $f(x)=Mx+t$,
the new directed displacement is $Mr$; it is equal to $r$ only when
$Mr=r$. If $M$ is singular, distinct sites can share a reading. An exact
source address, side, chart, or kernel coordinate can distinguish them.

Graph incidence is a separate witness. A cage graph $G=(V,E)$ can have more
than one geometric realization. A discrete ball is the set of sites reachable
in at most a bounded number of bond-graph steps, not a Euclidean ball. The
certificate must retain the original graph, permitted steps and budget.

## 2. Checked examples, organized by what moves

| Affine operation | Original carrier and what changes | Recovery witness | Checked report |
| --- | --- | --- | --- |
| Projection of a fixed carrier | Ideal dodecahedron; drop one coordinate without creating vertices. | The missing height side separates planar fibers (20 sites, 12 readings). | [C20 dodecahedral cage](C20-FOLD.md) |
| Oriented-edge interpolation / truncation | Icosahedron; new sites are (F(u,v)=(2u+v)/3). Truncation replaces the old vertices and changes incidence. | Original oriented edge, not just the new point. The resulting C60 graph has its own discrete-ball check. | [C60 buckyball](BUCKYBALL.md) |
| Interior edge subdivision | Truncated octahedron; retain original junctions and subdivide selected edges at thirds. This creates additional sites without deleting the junctions. | Parent edge and subdivision fraction; retained height separates the planar reading (72 sites, 40 readings). | [Gaudiene C72](GAUDIENE-PROJECTION.md) |
| Reflection and projection on a fixed labelled graph | Cubene carbon-skeleton labels; no new graph sites. | Reflection and height distinguish the four paired fibers (8 sites, 4 readings). | [Cubene](CUBENE-FOLD.md) |
| Reflection and projection on a fixed labelled graph | 1,7-quadricyclene carbon-skeleton labels; no new graph sites. | Height separates the two paired fibers; the other three are singletons (7 sites, 5 readings). | [1,7-quadricyclene](QUADRICYCLENE-FOLD.md) |

The reports link their Lean checks. The ideal coordinates and abstract labels
are mathematical models, not experimentally determined molecular geometries.
An affine operation on a finite cage does not itself prove a synthetic route,
bond lengths, electronic structure, stability or physical dynamics.

## 3. The families to map

These are construction lanes. A cage may appear in more than one lane if it has
different verified operations. Its graph identity and each operation remain
separate; two isomers are not automatically affine images of one another.

| Lane | Families and theoretical extensions | What the next certificate needs |
| --- | --- | --- |
| **Affine transport of the whole carrier** | Translation, reflection, rotation, shear, uniform or nonuniform scale of any existing cage, including theoretical coordinate models. | Matrix and translation, original and transformed endpoints, invertibility or kernel witness, transported edges. Graph identity is retained by the address map, not inferred from coordinate coincidence. |
| **Fixed carrier / projection** | All explicit geometric realizations of fullerene isomers; Platonic, Archimedean, Catalan, Johnson and other polyhedral cages; ideal cluster, borane/carborane and coordination-polyhedron skeletons; arbitrary finite cage realizations. | Exact coordinates or labels, actual edge/face incidence, linear reading, projected fibers, side/kernel witness. |
| **Affine edge creation** | Truncations of regular and irregular parent graphs; rectification (edge midpoints); iterated truncation and cantellation; subdivided polyhedra and graphyne/gaudiene cages. | Parent vertices and oriented edges, exact interpolation fractions, distinctness or explicit collisions, recovered incidence. Truncation is vertex creation, not a single affine map of the whole original graph. |
| **Face subdivision and chamber construction** | Goldberg–Coxeter constructions, geodesic domes, dual triangulations, symmetric fullerene families and their non-icosahedral counterparts. | Original face chart, integer triangular-lattice addresses, seam identifications, chart-to-chart incidence. A flat local subdivision need not be a global affine embedding of the sphere. |
| **Paired layers and prisms** | Polygonal prisms, antiprisms, capped prisms, prismane/cubane-like skeletons, layered and nested cages. | Layer index, original polygon address, inter-layer edges, displacement and projection recovery. Different chemistry or bond labels over one graph remain distinct models. |
| **Piecewise chart unfolding** | Polyhedral nets, facet chains, hinged cages, overlapping developable sheets and higher-dimensional polytope facets. | Original facet/chart and point address, hinge isometries, seam labels, overlap fibers. Piecewise isometries are not asserted to be one global affine map. |
| **Lattice quotient and capping** | Finite nanotube cages and fullerene caps, tubular or periodic graphyne cages, toroidal and higher-genus cages, theoretical folded sheets. | Original lattice address and period, winding/coset witness, seam and cap incidence, graph walk. Rolling onto a curved surface is generally nonlinear, not a global affine map. |
| **Patch replacement and changed connectivity** | Non-IPR fullerenes, bond rearrangements, cage growth/reduction, mixed-face theoretical cages, square/hexagon and pentagon/heptagon systems, defective or perforated cages. | Original and successor graphs, retained sites, deleted and inserted edges, explicit correspondence. Topology changes are not inferred from coordinate projection. |
| **Dual and incidence recoding** | Polyhedral duals, face-center graphs, truncated/expanded duals, incidence graphs and higher-dimensional polytope skeletons. | Vertex/face address, incidence relation and reverse map. Duality is not assumed to be an affine transformation. |
| **Radial or shell construction** | Nested fullerene onions, spherical-shell models, radial duals and theoretical concentric geometric cages. | Original shell and angular address; on one fixed shell an inversion may reduce to a fixed scale, but across shells it is nonlinear. See the separate [Hurwitz shell inversion](RADIAL-INVERSION.md). |
| **Abstract regular graph cages** | Degree/girth cages such as Petersen (3,5), Heawood (3,6), McGee (3,7), and arbitrary theoretical degree/girth constructions. | Exact adjacency and walk witnesses, regularity and girth. Minimum-order status additionally needs a lower bound or a complete exclusion certificate. Nonplanar graphs are not silently treated as molecular cages. |
| **Labels on a retained graph** | Strained alkene skeletons including cubene and 1,7-quadricyclene; heteroatom substitutions, endohedral/exohedral labels, bond-order variants, nested or decorated cage models. | Stable original graph identity and separate chemical/site labels. An abstract label projection is not evidence of physical realizability. |

This is an extensible map rather than a claim that all individual theoretical
cages have been enumerated. An unfamiliar finite cage can enter as its original
finite graph with exact coordinates or labels, then be classified by the
operation actually demonstrated.

## 4. Classical fullerenes: a bounded intake at each order

A classical fullerene graph is a cubic planar polyhedral graph with faces of
size five or six. On the sphere, Euler's identity and cubic incidence give

$$\sum_k(6-k)f_k=12,\qquad f_5=12,\qquad f_6=n/2-10.$$

This is a graph constraint, not an affine recovery theorem. If other face
sizes are allowed, keep the corresponding curvature terms instead of assuming
twelve pentagons. On a closed orientable surface of genus $g$, the sum is $12(1-g)$.

The full classical combinatorial family has an unbounded sequence of finite
orders: even n at least 20, except n=22. See
[Grünbaum and Motzkin](https://www.cambridge.org/core/journals/canadian-journal-of-mathematics/article/number-of-hexagons-and-the-simplicity-of-geodesics-on-certain-polyhedra/F000206761E310E4813F76CF9011DB63).
A practical intake is to choose one order, generate all nonisomorphic graphs at
that order, then attach certificates to their actual affine shapes. Do not
identify a formula (C_n) with one graph.

| Intake | Scope |
| --- | --- |
| Small/classical | C20, C24, C26, C28, C30, C32, C34, C36, C38, C40, C42, C44, C46, C48, C50, C52, C54, C56, C58, C60. C20 and the selected truncated-icosahedral C60 already have reports. |
| Larger classical | C62, C64, C66, C68, C70, C72, C74, C76, C78, C80, C82, C84, and every subsequent allowed even order. For C72, the classical IPR isomer and gaudiene are distinct graph families. |
| Isolated-pentagon-rule (IPR) | The unique C60 IPR isomer; none at C62–C68; IPR graphs exist at every even order at least 70 (see [this primary discussion](https://pmc.ncbi.nlm.nih.gov/articles/PMC2614729/)). IPR is a restriction on face adjacency, not another affine map. |
| Symmetric constructions | The icosahedral Goldberg–Coxeter family (n=20(h^2+hk+k^2)) for allowed nonzero lattice parameters; other symmetries and patch-generated graphs are separate. This formula is not the entire fullerene catalog. |

Published graph counts illustrate why the order alone does not determine the
shape. They are reference counts, not counts checked by this repository:

| Order | Classical isomers | IPR isomers |
| ---: | ---: | ---: |
| 20 | 1 | 0 |
| 22 | 0 | 0 |
| 24 | 1 | 0 |
| 60 | 1,812 | 1 |
| 70 | 8,149 | 1 |
| 72 | 11,190 | 1 |
| 80 | 31,924 | 7 |
| 84 | 51,592 | 24 |

See [Buckygen and its enumeration tables](https://arxiv.org/abs/1207.7010),
[IPR recursive generation](https://arxiv.org/abs/1501.02680),
[the Goldberg–Coxeter construction](https://www2.math.ethz.ch/EMIS/journals/EJC/Volume_11/PDF/v11i1r20.pdf),
and [plantri](https://users.cecs.anu.edu.au/~bdm/papers/plantri-full.pdf).
A generator can supply candidates and external reference counts. A complete
Lean enumeration at a fixed order also needs coverage, graph validity and
nonisomorphism, not pointwise checks alone.

## 5. Nonclassical and theoretical models

Keep these in the construction lanes above rather than treating them as
classical fullerene isomers:

- Square/hexagon cages, mixed pentagon/heptagon cages, arbitrary face sizes,
  toroidal cages and polyhedral patch replacements. The face-count identity
  constrains these families, but neither implies realizability nor enumerates
  all graphs at a fixed order.
- Graphyne-derived cages, gaudiene and proposed larger subdivided cage families.
  The ideal C72 gaudiene model keeps 24 junctions of a truncated octahedron,
  creates 48 interior edge sites, and has 84 edges. Its six square-derived and
  eight hexagon-derived faces become twelve-sided model cycles. See
  [Sundholm's original theoretical C72 study](https://pubs.rsc.org/en/content/articlepdf/2013/cp/c3cp51042e).
  Larger beta/gamma-like subdivisions belong to the same affine-address lane,
  without claiming every such graph is a stable chemical cage.
- Strained cage molecules and transient intermediates: cubene,
  1,7-quadricyclene, prismane/cubane-like and dodecahedral skeletons. Retain
  explicit graph and label distinctions; a mathematical graph can model a
  transient, theoretical or realized object without proving its chemistry.
  See [the cubene/quadricyclene study](https://www.nature.com/articles/s41557-025-02055-9).
- Theoretical nonclassical fullerenes with heptagons or defects, including
  models related to [hepta-C68 captured in derivatives](https://www.nature.com/articles/ncomms1431).
  The derivative result is not a proof of isolated bare-cage stability.
- Tube caps, nested cages, alternative elemental or decorated cages and
  general finite regular-graph cages. Their chemistry and graph-minimality
  statements have separate evidence boundaries.

## 6. The proof gate for each intake

1. Record the exact graph identity, vertex/edge/face addresses, and original
   geometry or explicit labels. Distinguish an embedding from the graph.
2. State the affine map or local affine construction. For a connectivity
   change, retain an explicit parent/successor incidence witness.
3. Check the displacement, projection equivalence classes and exact recovery
   information; measure information lost rather than assume invertibility.
4. Check graph connectivity and discrete-ball reachability at the stated
   budgets; a residue collision is not an exact membership witness.
5. For an enumerated family, record the order and generation method. A verified
   example is one certificate; family completeness and nonisomorphism are
   separate propositions.
6. Record the Lean replay outcome and outstanding gates. Keep physical
   interpretation, chemical evidence and mathematical results distinct.

Only the five linked models in Section 2 are recorded here as existing checked
examples. All other entries map the next work, including theoretical families;
they do not yet claim individual Lean certificates or an exhaustive
enumeration of their infinite unions.
