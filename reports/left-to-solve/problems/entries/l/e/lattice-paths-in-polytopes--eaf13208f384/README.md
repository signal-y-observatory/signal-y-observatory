# Lattice paths in polytopes

## Original question

Given a bounded polytope specified by its facet inequalities, is there an algorithm or criterion to decide whether any two of its lattice points can be joined by a lattice path remaining inside or on the boundary? The question allows the standard integer lattice. The author's comment specifies a path changing one coordinate at a time.

- [Original source](https://mathoverflow.net/questions/259513)
- [Catalog statement and evidence](https://lefttosolve.com/p/mo-259513)
- [Pinned Lean statement](https://github.com/lefttosolve2/open-math-agents/blob/3211839da681b6e2eb741bb15065194e640d95f4/statements/mo-259513.lean)

## Affine shape

Reviewed against the original statement.
**Shape:** Guarded lattice displacement and finite reachability.

The carrier is the exact set of feasible integer sites, not the whole ambient lattice. The move is one signed coordinate displacement; every visited site retains its original membership. A common translation carries the halfspace bounds with it, and a change of lattice basis must carry the step alphabet as well.

## Current checkpoint

### Original catalog proof

The [pinned statement](https://github.com/lefttosolve2/open-math-agents/blob/3211839da681b6e2eb741bb15065194e640d95f4/statements/mo-259513.lean) (blob 527c423a710516964a3cd1bb1d994b05c0e94438) represents a finite system of rational weak inequalities. Its graph uses exactly one coordinate changed by +1 or −1. A rational Fourier–Motzkin elimination tests for points outside the next integral box boundary; a successful cutoff includes every actual integer site, including boundary sites. The [landed proof](https://github.com/lefttosolve2/open-math-agents/blob/3211839da681b6e2eb741bb15065194e640d95f4/proofs/mo-259513.lean) (blob 31dd791922058b2ca23c190ca0894fcd2aa944c6) establishes exact rational feasibility through projection, existence of a successful finite cutoff under rational boundedness, and a graph isomorphism from the finite cutoff graph to the unrestricted feasible-site graph. The final Boolean is exactly pairwise connectivity, including the vacuous empty-site case. Credit stays with the catalog contributor [@faddat, PR 206324](https://github.com/lefttosolve2/open-math-agents/pull/206324).

Independent replay in Lean 4.33.1 at trust level zero passed using the pinned source definitions and proof body, with only narrowed Mathlib imports and replacement of the unfinished statement theorem by its identical proposition (OriginalStatement). The proof endpoint OMA.solution and the specialized cutoff-ball bridge both depend only on propext, Classical.choice and Quot.sound. No reliance on the original statement's sorry. The independent replay artifact SHA-256 is 2e4e07bd8e3a8780031f1d66bd2deb1cd7a2ba67580c2a72df6aa862aa471410. The catalog's proof is accepted pending review; the replay is not a novelty claim or a submission.

### Exact discrete-ball comparison

The existing [Signal Y graph-ball source](../../../../../../../verification/mathlib/SignalYGraphBall.lean) records a bounded move word, its endpoint, and the locked relation. Here an unrestricted ambient ball is insufficient: the graph is restricted to feasible sites so **every** intermediate address is an exact membership witness. For a finite graph of m original sites, the ball of radius m−1 equals the connected component; repeated vertices can be removed from a walk to obtain a path shorter than m. That gives a one-anchor saturation test when at least one site exists. The empty case is handled by the original universal pairwise condition.

[PolytopeGraphBall.lean](PolytopeGraphBall.lean) checks 13 declarations in Lean 4.33.1 at trust level zero with standard axioms or fewer: the zero ball, successive expansion, monotone budget, exact equivalence with reachability, finite saturation, one-anchor test, graph-isomorphism transport with unchanged length, exact cutoff Boolean, original membership and the affine lock at every retained vertex. The unit move is exactly a single-coordinate displacement ±1. In the temporary source replay, the checked graph isomorphism from the existing successful cutoff is passed to cutoff_ball: the returned Boolean is true exactly when every original site lies in each other site's radius-(m−1) ball, with m the size of the cutoff's actual feasible carrier. The finite graph criterion does not require an arbitrary search beyond that radius.

### Longer coordinate moves preserve connectivity

The original author permits changing one coordinate at a time. For a rational row c·p≤b, replacing coordinate i by k changes its value by exactly cᵢ(k−pᵢ). Between two feasible coordinate readings, every intermediate reading remains feasible: when cᵢ is nonnegative the upper endpoint bounds the row, and when it is nonpositive the lower endpoint does. This holds simultaneously for every original inequality, including equality on a boundary.

[PolytopeCoordinatePaths.lean](PolytopeCoordinatePaths.lean) checks 12 declarations in Lean 4.33.1 at trust level zero with standard axioms or fewer. For two actual feasible lattice sites differing only in coordinate i, it constructs a unit walk of length |qᵢ−pᵢ|. The ascending construction stops at the exact endpoint; the descending construction reverses the ascending walk. All intermediate sites carry feasibility, and zero displacement produces the empty walk. Conversely, each unit edge is a permitted one-coordinate jump. The two graphs therefore have exactly the same reachable pairs and the same pairwise connectivity, although a jump count and a unit-step budget are not interchangeable.

The pinned catalog proof was replayed again with three further exact bridges: catalogue_feasible_iff matches all original rational rows, catalogue_unit_iso identifies the original unit graph without changing sites or edges, and catalogue_jump_answer proves every successful trial returns true exactly when the original one-coordinate-jump graph is pairwise connected. All three passed with standard Lean axioms, independently of the unfinished statement. Replay SHA-256 cee651c5285caaaa0f834012a30d84d107cec520f46f793e8264d17faad8dff8. Compile PolytopeGraphBall.lean, then PolytopeCoordinatePaths.lean, and finally PolytopeAffineChart.lean with their directory on LEAN_PATH; both were checked at trust level zero.

### Exact affine lattice chart

Let E be a real linear equivalence from the coordinate space to the ambient space that carries the standard basis to the chosen lattice basis. With origin o, the address z∈ℤⁿ reads as x=o+E(z). For an ambient linear row pⱼ(x)≤βⱼ the matching coordinate data are cⱼᵢ=pⱼ(E(eᵢ)) and bⱼ=βⱼ−pⱼ(o). When those relative rows are rational, the original rational feasibility test applies. Translation cancels from the locked displacement:

    x₂−x₁ = E(z₂−z₁).

[PolytopeAffineChart.lean](PolytopeAffineChart.lean) checks 20 declarations in Lean 4.33.1 at trust level zero with standard axioms or fewer. The chart is injective; the exact row evaluation and membership are recovered in both directions, and the image of the feasible addresses is precisely the world lattice-site set. The chart is a graph isomorphism when the original move ±eᵢ is carried to ±E(eᵢ). Both directions retain the center-to-center walk and its length; every discrete ball and the connectivity test agree. Combining the checked coordinate-jump refinement with the chart gives the original one-coordinate-jump connectivity test in the transported lattice. Choosing a different move alphabet without transporting it is not an affine equivalence of graphs.

The pinned catalog replay additionally checks catalogue_world_answer: for any matching real affine chart with rational relative rows, every successful trial has the same Boolean as connectivity of the original world lattice graph under its carried step alphabet. Replay SHA-256 0e175f1989cd759063d120840f9323f49861c3aad9239884584d08d836a2fc85; all six replay declarations depend only on standard Lean axioms. The catalog's termination proof under rational boundedness is unchanged. The original question therefore has an affirmative algorithmic answer at the requested standard integer-lattice scope, with exact extension to a fixed affine lattice chart and rational relative facet data. Arbitrary noncomputable real inputs or a different prescribed move alphabet are not covered. This is a source-matched replay and proof bridge, not a new open-problem claim or a submission.

## Closed at the requested algorithmic scope

The finite rational cutoff, exact guarded graph reachability, one-coordinate versus unit-step equivalence, and fixed lattice-chart transport are now checked. Resume only if a different input representation or move alphabet is requested.
