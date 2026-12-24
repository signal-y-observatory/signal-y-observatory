# When do compatible affine maps glue?

## Original question

Given a family of convex subsets of real n-space, suppose each domain has its own real-valued affine map and the maps agree wherever their domains overlap. Find a condition depending only on the domains that guarantees one global affine map for **every** family of compatible local maps. The motivating application is a common affine social-welfare function across different sets of available utilities.

- [Original question](https://mathoverflow.net/questions/344759/necessary-and-sufficient-conditions-for-affine-maps-to-coincide-on-their-respect) (Johannes Treutlein)
- [Catalog entry](https://lefttosolve.com/p/mo-344759)
- [Pinned statement](https://github.com/lefttosolve2/open-math-agents/blob/3211839da681b6e2eb741bb15065194e640d95f4/statements/mo-344759.lean)
- [Pinned proof](https://github.com/lefttosolve2/open-math-agents/blob/3211839da681b6e2eb741bb15065194e640d95f4/proofs/mo-344759.lean), credited to connoranderson

The local intake label stated that the checked statement did not match. A direct comparison of the quantifiers corrects that label for this pinned proposition: it quantifies universally over compatible affine-map families and supplies a geometry-only criterion, just as the original asks.

## Affine shape

Keep each point's original domain label. The point x in domain i is represented by its homogeneous coordinate (1,x) in a separate copy of the vector space. Form finite linear combinations of these marked points, including for an infinite family of domains.

Let P be their linear span, T the map that adds the homogeneous coordinates and forgets the labels, and O the span of **actual overlap witnesses**: the difference between the i-copy and j-copy of the same point x when x belongs to both domains.

The original point and its domain address are distinct. T can erase a relation between labeled points; O records exactly those identifications implied by actual shared points, not merely intersecting affine hulls or a connected overlap graph.

## Checked criterion

$$P\cap\ker T=O.$$

The inclusion from right to left always holds: each overlap relation is supported on actual domain points and has zero coordinate sum. The reverse inclusion is precisely the missing guarantee. This is equivalent to the pinned catalog's condition $P\cap\ker T\subseteq O$.

The proof has two directions.

- **Sufficiency.** Homogenize each local affine map to a linear readout. Their sum on the separate labeled copies vanishes on O exactly when the local maps agree on actual overlaps. The kernel inclusion makes this readout constant on the fibers of T restricted to P. Factor it through the quotient by the kernel and identify that quotient with the exact image of T. Extend the linear functional from that image to the entire homogeneous space, then restrict to the slice with first coordinate 1. This recovers a global affine map whose values are the original local values.
- **Necessity.** If an element of P with zero coordinate sum is absent from O, a linear functional can vanish on all of O yet remain nonzero on this element. Its restrictions to the labeled domains are compatible. Any global affine map would send the same zero-coordinate relation to zero, contradicting that nonzero value. An unwitnessed relation therefore produces a family that cannot glue.

Convexity is not needed by this proof: the equality criterion holds for arbitrary sets of points, even an infinite index family. It guarantees existence, not uniqueness outside the affine span of the original domains. It does not imply that a graph with connected overlap labels has enough linear witnesses.

The pinned catalog proof was independently replayed in Lean 4.33.1, trust zero, exit 0, no warnings, standard axioms only. The imported placeholder was replaced by its identical proposition and the proof body preserved; targeted imports supplied all dependencies. Statement blob 2398889136a0117e31650e3e8d7b3ebe73563882; proof blob 6bd7afaae011726aa0f6a4de5b11f085cfb786f8; replay SHA-256 4c5e572529bbf1376739c1435b96821193cf5a7bc3f35172216d8b382675a252; output af941ee69dd7233461eab6de70b06fc5648471f014dc4ce4b1eb6f65ae9a5d5c. No external submission.

[AffineGluing.lean](AffineGluing.lean) independently checks marked-copy projection, actual overlap membership, always-valid inclusion, affine homogenization and restriction, compatible readouts, direct factorization through the kernel quotient and image, missing-relation separation, the equality criterion for arbitrary sets, and the original convex-family proposition. Thirteen declarations checked at trust zero with only standard axioms. Source SHA-256 1249c73e5ec38aaf263bc3489e88ee7bc6af9635d1335a2a1c94bae33b870c65; log 0cf119f3c02336489b3e4089648de655633bae250384f70a687b2a3e2b4a3c60.

The joined replay checks that the independent local theorem inhabits the exact original catalog proposition by definitional correspondence, not merely a similar informal claim. Joined source SHA-256 45117b15ebd117221e81c10039e1017e34b7ea26b63fe6b1dedfa3d3f45470a9; output a82c14ac2455cfdcc18e0db9a615b573d0296af48f179b0d1b0b7fd7cdb620c4.

## Finite rank test

When the set of domain labels is finite, the marked homogeneous carrier is finite-dimensional even if the individual domains are infinite. Lean selects finite spanning columns directly from the original marked points and the differences of copies of actual shared points. No replacement by an intersection of affine hulls is made.

Choose any invertible linear charts for the labeled space and the homogeneous space. Let Pₘ be the matrix of marked-point columns spanning P, Uₘ the matrix of their original coordinate sums (the projected columns), and Oₘ the matrix of actual overlap differences spanning O. The exact finite gate is

$$\operatorname{rank}(O_m)+\operatorname{rank}(U_m)=\operatorname{rank}(P_m).$$

This follows from rank-nullity on the restricted map T:P→Homogeneous, not the unrestricted map on the whole labeled ambient space. Its kernel is linearly equivalent to the lost relation space P ∩ ker T, and O is already contained there. Consequently equality of ranks forces equality of those spaces. Rank is computed from the span of the actual columns and is invariant under the chosen invertible coordinate charts. If the selected columns have not been proved to generate the original point and overlap spans, this is not a valid gluing test.

### A connected overlap is not enough

Take the two convex intervals [0,1] and [1,2]. They share exactly the point 1. Assign the local affine maps 0 and x−1, respectively. They agree at 1. Any global affine reading would have to take values 0 at 0, 0 at 1, and 1 at 2, which is impossible. The example is now Lean-checked on the original convex sets.

With homogeneous coordinates in each domain the marked points at the two endpoints of each interval give

$$P_m=\begin{pmatrix}1&1&0&0\\0&1&0&0\\0&0&1&1\\0&0&1&2\end{pmatrix},\quad
U_m=\begin{pmatrix}1&1&1&1\\0&1&1&2\end{pmatrix},\quad
O_m=\begin{pmatrix}1\\1\\-1\\-1\end{pmatrix}.$$

Their ranks are 4, 2 and 1 (exact rational elimination confirms these numerical ranks). The overlap accounts for one of the two lost independent relations; the rank gate fails since 1+2<4. The numerical calculation is illustrative, while convexity, actual overlap, local compatibility, and impossibility of a global affine map are separately Lean-checked. The overlap graph is connected but does not supply enough witnesses.

[AffineGluingRank.lean](AffineGluingRank.lean) passed eleven trust-zero checks, no warnings, only standard axioms. The previous AffineGluing.lean was recompiled at trust zero as its dependency. Source SHA-256 38edcef228be19c11331a991675865e1f24ff6011284714b2eea62ed93d885b8; output fcc07e6c72f7933afc703a0d1d5ae68af1f6f90bd2cf340924bc79c398ab5265; base replay output 0cf119f3c02336489b3e4089648de655633bae250384f70a687b2a3e2b4a3c60.

To replay from the repository root on a POSIX terminal with Lean and mathlib:

```sh
dir="$PWD/reports/left-to-solve/problems/entries/n/0/necessary-and-sufficient-conditions-for-affine-m--01bc0c483e78"
out="$(mktemp -d)"
lake env lean --trust=0 -j1 --root="$dir" -o "$out/AffineGluing.olean" "$dir/AffineGluing.lean"
lake env sh -c 'export LEAN_PATH="$1:$LEAN_PATH"; lean --trust=0 -j1 --root="$2" "$2/AffineGluingRank.lean"' sh "$out" "$dir"
```

## Scope and next question

Original universal affine-extension criterion and finite rank refinement are checked. The finite rule requires certified generators and exact ranks; no effective algorithm is claimed for arbitrary real domains presented without data. Move to [covering all but k points with affine subspaces](https://mathoverflow.net/questions/118135/covering-all-but-k-points-with-affine-subspaces), which retains a different exact finite-set obligation.
