# Grand Challenges by midpoint

A midpoint is the proved relationship shared by the original hypotheses and the intended result. Work on what is still different. A checked construction does not establish a stronger conclusion.

**Scope:** all 50 questions from the 25 December Grand Challenges intake. On 26 December, 49 catalog pages could be rechecked: 48 displayed open, one displayed known (Chowla; not confirmation of the full conjecture). Sarnak's page was unavailable in the rescan. No new full root is proved. The 50 original questions remain distinct.

[Whole-repository midpoint audit](../../../proofs/MIDPOINTS.md) · [Proof-file register](../../../proofs/MIDPOINT-SOURCES.tsv) · [Original problem map](../PROBLEMS.md)

**Current construction:** [Hadamard balanced blocks](https://lefttosolve.com/p/Hadamard.HadamardConjecture.R1.H3.R1.H3.R2.H2). Move from the required intersection mass backward to an actual family of balanced blocks. The incidence and Gram checks already exist; the construction does not.

**Receipts:** Goldbach H1 [merged](https://github.com/lefttosolve2/open-math-agents/pull/369054); Goldbach H2 [awaiting review](https://github.com/lefttosolve2/open-math-agents/pull/371334) and Lang–Trotter R2.H2 [awaiting review](https://github.com/lefttosolve2/open-math-agents/pull/373366) passed the official local checker. Remote infrastructure faults did not give a mathematical verdict. Neither root is solved. No leaderboard credit is asserted.

<details markdown="1">
<summary>Coordinate change and displacement · 7 questions</summary>

- **[Resolution of singularities in positive characteristic.](../problems/entries/r/9/resolution-of-singularities-in-positive-characte--94de7ce4d0b7/README.md)]** · Open root · mixed structure

    **Original target:** Preserve its birational class; construct a proper birational smooth model.

    **Shared midpoint:** [AffineGlueRecovery](../../../SignalY/AffineGlueRecovery.lean) (coordinate_recovery, affine_glue): Coordinate and coefficient recovery for modeled tagged affine state.

    **Remaining gate:** Affine coordinate recovery is local linear algebra, not resolution by birational modifications.

    [catalog](https://lefttosolve.com/p/AlgebraicGeometry.resolution_of_singularities) · [pinned Lean](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Wikipedia/ResolutionOfSingularities.lean#L105)

- **[Inverse Galois problem](../problems/entries/i/2/inverse-galois-problem--20d5184679cd/README.md)]** · Open root · mixed structure

    **Original target:** Every finite group realized as a Galois group over the rationals.

    **Shared midpoint:** [ExactGroupCommutator](../../../SignalY/ExactGroupCommutator.lean) (diff_common_add, group_displacement_level): Common-shift displacement and group commutator filtration in the modeled carrier.; [ConvexActionUniformity](../problems/entries/a/9/affine-endomaps-and-isometries-of-convex-bodies--96b6496f337e/ConvexActionUniformity.lean) (uniformity_necessary, separated_pairs_obstruction): Continuous injective isometric realization of compact actions forces equicontinuity.

    **Remaining gate:** Representing a group or preserving its multiplication does not produce a field extension.

    [catalog](https://lefttosolve.com/p/InverseGalois.inverse_galois_problem) · [pinned Lean](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Wikipedia/InverseGalois.lean#L53)

- **[Novikov conjecture](../problems/entries/n/f/novikov-conjecture--fe46480fd7bd/README.md)]** · Open root · mixed structure

    **Original target:** Higher signatures invariant under oriented homotopy equivalence.

    **Shared midpoint:** [ConvexActionUniformity](../problems/entries/a/9/affine-endomaps-and-isometries-of-convex-bodies--96b6496f337e/ConvexActionUniformity.lean) (uniformity_necessary, separated_pairs_obstruction): Continuous injective isometric realization of compact actions forces equicontinuity.

    **Remaining gate:** Metric or affine-action equivalence is a different relation from homotopy and does not supply characteristic-class invariance.

    [catalog](https://lefttosolve.com/p/wp-novikov-conjecture) · [pinned Lean](https://github.com/lefttosolve2/open-math-agents/blob/3211839da681b6e2eb741bb15065194e640d95f4/statements/wp-novikov-conjecture.lean)

- **[Jacobian conjecture](../problems/entries/j/a/jacobian-conjecture--a9c43eec0567/README.md)]** · Open root · mixed structure

    **Original target:** Global polynomial inverse over every characteristic-zero field in scope.

    **Shared midpoint:** [AffineLinearReconstruction](../../../SignalY/AffineLinearReconstruction.lean) (left_inverse_exact, nullspace_obstruction, composed_inverse): Left inverse implies injectivity; kernel obstruction and composition for represented maps.

    **Remaining gate:** Linear left-inverse recovery covers the genuinely affine subcase only; polynomial local Jacobian is not a global inverse.

    [catalog](https://lefttosolve.com/p/JacobianConjecture.jacobian_conjecture_two_variables) · [pinned Lean](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Wikipedia/JacobianConjecture.lean#L118)

- **[Weak cosmic censorship conjecture](../problems/entries/w/a/weak-cosmic-censorship-conjecture--a44637c5186e/README.md)]** · Open root · mixed structure

    **Original target:** Generic future null infinity completeness in the maximal globally hyperbolic development.

    **Shared midpoint:** [ConvexActionUniformity](../problems/entries/a/9/affine-endomaps-and-isometries-of-convex-bodies--96b6496f337e/ConvexActionUniformity.lean) (uniformity_necessary, separated_pairs_obstruction): Continuous injective isometric realization of compact actions forces equicontinuity.

    **Remaining gate:** Affine/metric action controls only coordinate examples; no Einstein evolution, causal or genericity theorem.

    [catalog](https://lefttosolve.com/p/wpc-weak-cosmic-censorship) · [pinned Lean](https://github.com/lefttosolve2/open-math-agents/blob/3211839da681b6e2eb741bb15065194e640d95f4/statements/wpc-weak-cosmic-censorship.lean)

- **[Mumford–Tate conjecture](../problems/entries/m/7/mumfordtate-conjecture--7228bc4f4039/README.md)]** · Open root · mixed structure

    **Original target:** Equality of the indicated connected groups for the given abelian variety.

    **Shared midpoint:** [ExactGroupCommutator](../../../SignalY/ExactGroupCommutator.lean) (diff_common_add, group_displacement_level): Common-shift displacement and group commutator filtration in the modeled carrier.; [AffineRankCertificate](../../../SignalY/AffineRankCertificate.lean) (scaled_exact, scaled_trivial_kernel): Exact scaled inverse and trivial kernel under its hypotheses.

    **Remaining gate:** Finite matrix group and rank facts do not identify the arithmetic Galois/period groups.

    [catalog](https://lefttosolve.com/p/wpc-mumford-tate-conjecture) · [pinned Lean](https://github.com/lefttosolve2/open-math-agents/blob/3211839da681b6e2eb741bb15065194e640d95f4/statements/wpc-mumford-tate-conjecture.lean)

- **[Cramér's Conjecture](../problems/entries/c/c/cramer-s-conjecture--c1c96a7a6529/README.md)]** · Open root · direct operation

    **Original target:** Next-prime membership and gap O(log² p) uniformly asymptotically.

    **Shared midpoint:** [ExactGroupCommutator](../../../SignalY/ExactGroupCommutator.lean) (diff_common_add, group_displacement_level): Common-shift displacement and group commutator filtration in the modeled carrier.; [SetspacePrime](../../../SignalY/SetspacePrime.lean) (least_irreducible, extend_closed): Least missing member of a closed multiplicative carrier is irreducible; closure extension.

    **Remaining gate:** Displacement is affine but shifting need not preserve primality or consecutiveness; no prime-gap upper bound.

    [catalog](https://lefttosolve.com/p/CramerConjecture.cramer_conjecture) · [pinned Lean](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Wikipedia/CramerConjecture.lean#L92)

</details>

<details markdown="1">
<summary>Affine combinations and generation · 3 questions</summary>

- **[Hodge conjecture](../problems/entries/h/0/hodge-conjecture--086faceaf209/README.md)]** · Open root · mixed structure

    **Original target:** Rational Hodge classes must lie in the span of algebraic cycles.

    **Shared midpoint:** [AffineGlueRecovery](../../../SignalY/AffineGlueRecovery.lean) (coordinate_recovery, affine_glue): Coordinate and coefficient recovery for modeled tagged affine state.; [AffineRankCertificate](../../../SignalY/AffineRankCertificate.lean) (scaled_exact, scaled_trivial_kernel): Exact scaled inverse and trivial kernel under its hypotheses.

    **Remaining gate:** Linear span recovery does not construct algebraic cycles; compare the Lean chain formulation with the classical cohomological statement.

    [catalog](https://lefttosolve.com/p/wp-hodge-conjecture) · [pinned Lean](https://github.com/lefttosolve2/open-math-agents/blob/3211839da681b6e2eb741bb15065194e640d95f4/statements/wp-hodge-conjecture.lean)

- **[Tate conjecture](../problems/entries/t/a/tate-conjecture--a8ee6dad227e/README.md)]** · Open root · mixed structure

    **Original target:** Every specified invariant class generated by algebraic cycles.

    **Shared midpoint:** [AffineGlueRecovery](../../../SignalY/AffineGlueRecovery.lean) (coordinate_recovery, affine_glue): Coordinate and coefficient recovery for modeled tagged affine state.; [AffineRankCertificate](../../../SignalY/AffineRankCertificate.lean) (scaled_exact, scaled_trivial_kernel): Exact scaled inverse and trivial kernel under its hypotheses.

    **Remaining gate:** Exact vector span is only the linear layer; algebraicity and étale comparison remain.

    [catalog](https://lefttosolve.com/p/wp-tate-conjecture) · [pinned Lean](https://github.com/lefttosolve2/open-math-agents/blob/3211839da681b6e2eb741bb15065194e640d95f4/statements/wp-tate-conjecture.lean)

- **[Fujita conjecture](../problems/entries/f/7/fujita-conjecture--78ac3902229c/README.md)]** · Open root · mixed structure

    **Original target:** Global generation for m≥n+1 and very ampleness for m≥n+2 in classical scope.

    **Shared midpoint:** [AffineGlueRecovery](../../../SignalY/AffineGlueRecovery.lean) (coordinate_recovery, affine_glue): Coordinate and coefficient recovery for modeled tagged affine state.; [AffineRankCertificate](../../../SignalY/AffineRankCertificate.lean) (scaled_exact, scaled_trivial_kernel): Exact scaled inverse and trivial kernel under its hypotheses.

    **Remaining gate:** A checked affine interpolation span does not produce global holomorphic sections or separate points and tangents.

    [catalog](https://lefttosolve.com/p/wp-fujita-conjecture) · [pinned Lean](https://github.com/lefttosolve2/open-math-agents/blob/3211839da681b6e2eb741bb15065194e640d95f4/statements/wp-fujita-conjecture.lean)

</details>

<details markdown="1">
<summary>Projection, fibers and residues · 9 questions</summary>

- **[Do one-way functions exist?](../problems/entries/d/d/do-one-way-functions-exist--d2514b127698/README.md)]** · Open root · mixed structure

    **Original target:** Output equality and input distribution; inversion probability negligible.

    **Shared midpoint:** [AffineLinearReconstruction](../../../SignalY/AffineLinearReconstruction.lean) (left_inverse_exact, nullspace_obstruction, composed_inverse): Left inverse implies injectivity; kernel obstruction and composition for represented maps.

    **Remaining gate:** An information-loss fiber is not a computational hardness certificate. Injective functions may also be hard to invert.

    [catalog](https://lefttosolve.com/p/wpc-one-way-functions) · [pinned Lean](https://github.com/lefttosolve2/open-math-agents/blob/3211839da681b6e2eb741bb15065194e640d95f4/statements/wpc-one-way-functions.lean)

- **[Elliott–Halberstam conjecture](../problems/entries/e/c/elliotthalberstam-conjecture--c24339a1a815/README.md)]** · Open root · direct operation

    **Original target:** Preserve exact congruence membership; bound the average prime-count discrepancy up to x^θ.

    **Shared midpoint:** [ExactResidueLift](../../../SignalY/ExactResidueLift.lean) (lift_exists_iff_gcd, canonical_parameter_unique): Existence of modular lift iff gcd divides the residual; canonical parameter uniqueness.; [SetspacePrime](../../../SignalY/SetspacePrime.lean) (least_irreducible, extend_closed): Least missing member of a closed multiplicative carrier is irreducible; closure extension.

    **Remaining gate:** Congruence lifting does not imply uniform analytic prime distribution.

    [catalog](https://lefttosolve.com/p/ElliottHalberstamConjecture.elliott_halberstam) · [pinned Lean](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Wikipedia/ElliottHalberstamConjecture.lean#L51)

- **[Grothendieck–Katz p-curvature conjecture](../problems/entries/g/a/grothendieckkatz-p-curvature-conjecture--ac87e816467b/README.md)]** · Open root · mixed structure

    **Original target:** The stated vanishing p-curvature implication to algebraic solutions.

    **Shared midpoint:** [ExactResidueLift](../../../SignalY/ExactResidueLift.lean) (lift_exists_iff_gcd, canonical_parameter_unique): Existence of modular lift iff gcd divides the residual; canonical parameter uniqueness.; [AffineLinearReconstruction](../../../SignalY/AffineLinearReconstruction.lean) (left_inverse_exact, nullspace_obstruction, composed_inverse): Left inverse implies injectivity; kernel obstruction and composition for represented maps.

    **Remaining gate:** Finite modular lifts do not give algebraicity of differential solutions; audit exact formulation before reuse.

    [catalog](https://lefttosolve.com/p/wp-grothendieck-katz-p-curvature-conjecture) · [pinned Lean](https://github.com/lefttosolve2/open-math-agents/blob/3211839da681b6e2eb741bb15065194e640d95f4/statements/wp-grothendieck-katz-p-curvature-conjecture.lean)

- **[The Bateman-Horn Conjecture](../problems/entries/t/6/the-bateman-horn-conjecture--68370e17745a/README.md)]** · Open root · mixed structure

    **Original target:** Admissible irreducible polynomials obey the predicted asymptotic joint prime count.

    **Shared midpoint:** [ExactResidueLift](../../../SignalY/ExactResidueLift.lean) (lift_exists_iff_gcd, canonical_parameter_unique): Existence of modular lift iff gcd divides the residual; canonical parameter uniqueness.; [SetspacePrime](../../../SignalY/SetspacePrime.lean) (least_irreducible, extend_closed): Least missing member of a closed multiplicative carrier is irreducible; closure extension.

    **Remaining gate:** Exact local roots are ingredients, not prime-value asymptotics or convergence of the predicted density.

    [catalog](https://lefttosolve.com/p/BatemanHornConjecture.bateman_horn_conjecture) · [pinned Lean](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Wikipedia/BatemanHornConjecture.lean#L82)

- **[Cohen–Lenstra Heuristic (Imaginary Quadratic Case, $u = 0$)](../problems/entries/c/b/cohenlenstra-heuristic-imaginary-quadratic-case--b541a4339804/README.md)]** · Open root · mixed structure

    **Original target:** Limiting distribution of odd-p Sylow groups with the specified weights.

    **Shared midpoint:** [ExactResidueLift](../../../SignalY/ExactResidueLift.lean) (lift_exists_iff_gcd, canonical_parameter_unique): Existence of modular lift iff gcd divides the residual; canonical parameter uniqueness.; [ExactGroupCommutator](../../../SignalY/ExactGroupCommutator.lean) (diff_common_add, group_displacement_level): Common-shift displacement and group commutator filtration in the modeled carrier.

    **Remaining gate:** Finite residue and group structure do not count number fields or determine the distribution.

    [catalog](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture) · [pinned Lean](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Wikipedia/CohenLenstraHeuristics.lean#L83)

- **[Littlewood conjectures](../problems/entries/l/d/littlewood-conjectures--d35c40d149fd/README.md)]** · Open root · direct operation

    **Original target:** Simultaneous residues approach zero at the multiplicative rate liminf n·dist(nα,ℤ)·dist(nβ,ℤ)=0.

    **Shared midpoint:** [AffineApproximationChart](../problems/entries/a/f/a-khintchine-type-theorem-for-affine-subspaces--fce2358122ae/AffineApproximationChart.lean) (exact_row_residual, integer_translate_hit_iff): Graph residual and invariance of approximation hits under integer translation.; [ExactResidueLift](../../../SignalY/ExactResidueLift.lean) (lift_exists_iff_gcd, canonical_parameter_unique): Existence of modular lift iff gcd divides the residual; canonical parameter uniqueness.

    **Remaining gate:** Existing integer-translation invariance and approximation charts are genuine shared operations; the multiplicative uniform-in-α,β limit remains. The staged canonical residue/wedge and clipped strip calculations are checked; universal covering remains at the [exact residue-cover step](https://lefttosolve.com/p/LittlewoodConjecture.littlewood_conjecture.R1.H2.R1.H2.R2.H2).

    [catalog](https://lefttosolve.com/p/LittlewoodConjecture.littlewood_conjecture) · [pinned Lean](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Wikipedia/LittlewoodConjecture.lean#L46)

- **[Weight monodromy conjecture](../problems/entries/w/7/weight-monodromy-conjecture--713803a688e0/README.md)]** · Open root · mixed structure

    **Original target:** Pure weights of each stipulated graded piece.

    **Shared midpoint:** [ExactResidueLift](../../../SignalY/ExactResidueLift.lean) (lift_exists_iff_gcd, canonical_parameter_unique): Existence of modular lift iff gcd divides the residual; canonical parameter uniqueness.; [TernarySpectrumQuotient](../problems/entries/h/7/how-is-the-structure-of-spectrum-in-cap-sets-wit--78f44589a70c/TernarySpectrumQuotient.lean) (quotient_rank, quotientCharacter_injective, factors_iff): Exact ternary frequency quotient rank and character recovery.

    **Remaining gate:** Residue and quotient rank accounting do not prove the arithmetic weight statement.

    [catalog](https://lefttosolve.com/p/wp-weight-monodromy-conjecture) · [pinned Lean](https://github.com/lefttosolve2/open-math-agents/blob/3211839da681b6e2eb741bb15065194e640d95f4/statements/wp-weight-monodromy-conjecture.lean)

- **[Lang–Trotter conjecture (fixed trace)](../problems/entries/l/7/langtrotter-conjecture-fixed-trace--74f10f119e18/README.md)]** · Open root · mixed structure

    **Original target:** Fixed-trace prime-count asymptotic with the prescribed density constant.

    **Shared midpoint:** [ExactResidueLift](../../../SignalY/ExactResidueLift.lean) (lift_exists_iff_gcd, canonical_parameter_unique): Existence of modular lift iff gcd divides the residual; canonical parameter uniqueness.; [AffineRankCertificate](../../../SignalY/AffineRankCertificate.lean) (scaled_exact, scaled_trivial_kernel): Exact scaled inverse and trivial kernel under its hypotheses.

    **Remaining gate:** Residue and coordinate reconstruction are local; global Frobenius equidistribution at fixed trace and the asymptotic are missing. The direct Hasse-coefficient attempt recovered the exact centered trace for p>16 and agreed with 89 independent point counts, but does not establish its frequency. H1 actual bounded index is a classical theorem still needing formalization; H2 submitted; H3 parked. [Hasse invariant source](https://math.mit.edu/~drew/BristolLecture3.pdf).

    [catalog](https://lefttosolve.com/p/wpc-lang-trotter-conjecture) · [pinned Lean](https://github.com/lefttosolve2/open-math-agents/blob/3211839da681b6e2eb741bb15065194e640d95f4/statements/wpc-lang-trotter-conjecture.lean)

- **[The integer factorization problem](../problems/entries/t/8/the-integer-factorization-problem--844579473b4c/README.md)]** · Open root · mixed structure

    **Original target:** Complete prime factor list computable in polynomial time.

    **Shared midpoint:** [SetspacePrime](../../../SignalY/SetspacePrime.lean) (least_irreducible, extend_closed): Least missing member of a closed multiplicative carrier is irreducible; closure extension.; [ExactResidueLift](../../../SignalY/ExactResidueLift.lean) (lift_exists_iff_gcd, canonical_parameter_unique): Existence of modular lift iff gcd divides the residual; canonical parameter uniqueness.

    **Remaining gate:** Least-missing irreducibility and modular witnesses guarantee neither efficient factor recovery nor the complexity bound.

    [catalog](https://lefttosolve.com/p/PolyTime.isPolyTime_primeFactorsList) · [pinned Lean](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Wikipedia/IntegerFactorization.lean#L52)

</details>

<details markdown="1">
<summary>Iterated and conditional transport · 11 questions</summary>

- **[P ≠ NP](../problems/entries/p/6/p-np--6267fd5fcb92/README.md)]** · Open root · mixed structure

    **Original target:** Same decision relation; polynomial-time verification versus polynomial-time decision.

    **Shared midpoint:** [AffinePathComposition](../../../SignalY/AffinePathComposition.lean) (move_append, locked_append): Concatenated movement is composition; locked path transport.

    **Remaining gate:** Composition of a certified path is not a polynomial-time algorithm or a class separation.

    [catalog](https://lefttosolve.com/p/ComplexityTheory.P_ne_NP) · [pinned Lean](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Millennium/PvsNP.lean#L45)

- **[P = BPP](../problems/entries/p/f/p-bpp--f71223ca870a/README.md)]** · Open root · mixed structure

    **Original target:** Same accepted language; bounded error replaced by deterministic polynomial time.

    **Shared midpoint:** [AffinePathComposition](../../../SignalY/AffinePathComposition.lean) (move_append, locked_append): Concatenated movement is composition; locked path transport.

    **Remaining gate:** Composition or replay of one execution does not eliminate randomness within polynomial cost.

    [catalog](https://lefttosolve.com/p/ComplexityTheory.P_eq_BPP) · [pinned Lean](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Millennium/PvsNP.lean#L61)

- **[Tarski's exponential function problem.](../problems/entries/t/0/tarski-s-exponential-function-problem--0772dda13c8f/README.md)]** · Open root · no demonstrated bridge

    **Original target:** Truth in the complete real exponential theory, with termination on all sentences.

    **Shared midpoint:** No demonstrated existing affine bridge.

    **Remaining gate:** No demonstrated affine carrier for arbitrary exponential quantifiers, and no decision procedure.

    [catalog](https://lefttosolve.com/p/TarskiExponentialFunctionProblem.tarski_exponential_function_problem) · [pinned Lean](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Wikipedia/TarskiExponentialFunctionProblem.lean#L75)

- **[Conjectures about the Mandelbrot and Multibrot sets — MLC](../problems/entries/c/5/conjectures-about-the-mandelbrot-and-multibrot-s--50b85de7d820/README.md)]** · Open root · mixed structure

    **Original target:** Local connectivity of the entire Mandelbrot set.

    **Shared midpoint:** [CollatzAffineReceipt](../../affine/iterated-transport/collatz/CollatzAffineReceipt.lean) (every_finite_orbit, branch_recovery): Exact affine formula conditional on finite Collatz itinerary; branch recovery.

    **Remaining gate:** Branchwise affine orbit receipts for integers do not control nonlinear complex parameter topology.

    [catalog](https://lefttosolve.com/p/Mandelbrot.MLC) · [pinned Lean](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Wikipedia/Mandelbrot.lean#L111)

- **[Dynamic optimality conjecture for splay trees](../problems/entries/d/5/dynamic-optimality-conjecture-for-splay-trees--51ef3620ce0c/README.md)]** · Open root · mixed structure

    **Original target:** BST order and same request sequence; constant-factor competitiveness against an optimum.

    **Shared midpoint:** [AffinePathComposition](../../../SignalY/AffinePathComposition.lean) (move_append, locked_append): Concatenated movement is composition; locked path transport.; [SignalYGraphBall](../../../verification/mathlib/SignalYGraphBall.lean) (budget_monotone, translate_ball_iff): Budget monotonicity and translation equivalence for additive balls.

    **Remaining gate:** Reachability and legal composition do not compare the accumulated online and offline costs.

    [catalog](https://lefttosolve.com/p/wpc-dynamic-optimality) · [pinned Lean](https://github.com/lefttosolve2/open-math-agents/blob/3211839da681b6e2eb741bb15065194e640d95f4/statements/wpc-dynamic-optimality.lean)

- **[NP ≠ coNP](../problems/entries/n/6/np-conp--630bae82324f/README.md)]** · Open root · mixed structure

    **Original target:** NP differs from coNP.

    **Shared midpoint:** [AffinePathComposition](../../../SignalY/AffinePathComposition.lean) (move_append, locked_append): Concatenated movement is composition; locked path transport.

    **Remaining gate:** A legal certificate transfer does not separate the complexity classes.

    [catalog](https://lefttosolve.com/p/ComplexityTheory.NP_ne_coNP) · [pinned Lean](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Millennium/PvsNP.lean#L53)

- **[Sarnak conjecture](../problems/entries/s/e/sarnak-conjecture--ed89e7b00d79/README.md)]** · Current catalog page not rechecked · mixed structure

    **Original target:** Weighted averages vanish for each continuous observable.

    **Shared midpoint:** [CollatzAffineReceipt](../../affine/iterated-transport/collatz/CollatzAffineReceipt.lean) (every_finite_orbit, branch_recovery): Exact affine formula conditional on finite Collatz itinerary; branch recovery.; [SetspaceSpectral](../../../SignalY/SetspaceSpectral.lean) (telescope, root_power, norm_transfer): Finite algebraic series and conditional root/norm identities.

    **Remaining gate:** Finite orbit recovery and algebraic cancellation identities do not imply Möbius disjointness.

    [catalog](https://lefttosolve.com/p/wp-sarnak-conjecture) · [pinned Lean](https://github.com/lefttosolve2/open-math-agents/blob/3211839da681b6e2eb741bb15065194e640d95f4/statements/wp-sarnak-conjecture.lean)

- **[Černý Conjecture](../problems/entries/c/0/cerny-conjecture--075d611ff24d/README.md)]** · Open root · mixed structure

    **Original target:** One word collapses all states with length at most (n−1)².

    **Shared midpoint:** [AffinePathComposition](../../../SignalY/AffinePathComposition.lean) (move_append, locked_append): Concatenated movement is composition; locked path transport.; [SignalYGraphBall](../../../verification/mathlib/SignalYGraphBall.lean) (budget_monotone, translate_ball_iff): Budget monotonicity and translation equivalence for additive balls.; [AffineLinearReconstruction](../../../SignalY/AffineLinearReconstruction.lean) (left_inverse_exact, nullspace_obstruction, composed_inverse): Left inverse implies injectivity; kernel obstruction and composition for represented maps.

    **Remaining gate:** Compose maps and count budget, but a noninjective subset-image reset is not the existing translated ball; universal quadratic bound remains. The staged compatible affine-carrier reset bound is checked; arbitrary DFA maps do not descend automatically; see the [hard-pair step](https://lefttosolve.com/p/CernyConjecture.cerny_conjecture.R1.H1).

    [catalog](https://lefttosolve.com/p/CernyConjecture.cerny_conjecture) · [pinned Lean](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Wikipedia/CernyConjecture.lean#L60)

- **[Babai–Seress Conjecture (Conjecture 1.7)](../problems/entries/b/2/babaiseress-conjecture-conjecture-1-7--2fb886ac918f/README.md)]** · Open root · mixed structure

    **Original target:** Uniform polylogarithmic worst-case Cayley diameter.

    **Shared midpoint:** [SignalYGraphBall](../../../verification/mathlib/SignalYGraphBall.lean) (budget_monotone, translate_ball_iff): Budget monotonicity and translation equivalence for additive balls.; [ExactGroupCommutator](../../../SignalY/ExactGroupCommutator.lean) (diff_common_add, group_displacement_level): Common-shift displacement and group commutator filtration in the modeled carrier.

    **Remaining gate:** An additive translation ball and a commutator residue identity do not bound all noncommutative Cayley diameters. The checked conditional escape witness requires an actual ball with enough distinct elements; general polylogarithmic radius missing at the [escape step](https://lefttosolve.com/p/BabaiSeressConjectures.babai_seress_conjecture.R3.H1).

    [catalog](https://lefttosolve.com/p/BabaiSeressConjectures.babai_seress_conjecture) · [pinned Lean](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Wikipedia/DiameterSimpleFiniteGroups.lean#L168)

- **[The Andrews-Curtis conjecture.](../problems/entries/t/6/the-andrews-curtis-conjecture--623c6fe72133/README.md)]** · Open root · mixed structure

    **Original target:** Reach the standard relators under the permitted equivalence.

    **Shared midpoint:** [AffinePathComposition](../../../SignalY/AffinePathComposition.lean) (move_append, locked_append): Concatenated movement is composition; locked path transport.; [ExactGroupCommutator](../../../SignalY/ExactGroupCommutator.lean) (diff_common_add, group_displacement_level): Common-shift displacement and group commutator filtration in the modeled carrier.

    **Remaining gate:** Composition and group residues do not establish orbit completeness in a free group.

    [catalog](https://lefttosolve.com/p/AndrewsCurtis.andrews_curtis_conjecture) · [pinned Lean](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Wikipedia/AndrewsCurtis.lean#L77)

- **[Does the Jones polynomial detect the unknot?](../problems/entries/d/d/does-the-jones-polynomial-detect-the-unknot--d7135f6c279b/README.md)]** · Open root · mixed structure

    **Original target:** Jones polynomial equal to 1 forces the unknot under Markov equivalence.

    **Shared midpoint:** [AffinePathComposition](../../../SignalY/AffinePathComposition.lean) (move_append, locked_append): Concatenated movement is composition; locked path transport.

    **Remaining gate:** A preserved invariant need not distinguish equivalence classes; no completeness theorem.

    [catalog](https://lefttosolve.com/p/wpc-jones-unknot) · [pinned Lean](https://github.com/lefttosolve2/open-math-agents/blob/3211839da681b6e2eb741bb15065194e640d95f4/statements/wpc-jones-unknot.lean)

</details>

<details markdown="1">
<summary>Incidence, intersection and coverage · 8 questions</summary>

- **[Is graph isomorphism in P?](../problems/entries/i/6/is-graph-isomorphism-in-p--6b092e5464e6/README.md)]** · Open root · direct operation

    **Original target:** Graph isomorphism is preserved; decide isomorphism in polynomial time.

    **Shared midpoint:** [SignalYGraphBall](../../../verification/mathlib/SignalYGraphBall.lean) (budget_monotone, translate_ball_iff): Budget monotonicity and translation equivalence for additive balls.

    **Remaining gate:** Graph reachability is not an isomorphism test or a polynomial-time complexity guarantee.

    [catalog](https://lefttosolve.com/p/wpc-graph-isomorphism-in-p) · [pinned Lean](https://github.com/lefttosolve2/open-math-agents/blob/3211839da681b6e2eb741bb15065194e640d95f4/statements/wpc-graph-isomorphism-in-p.lean)

- **[Union-closed sets conjecture](../problems/entries/u/7/union-closed-sets-conjecture--7969f7cb2416/README.md)]** · Open root · mixed structure

    **Original target:** A nontrivial union-closed family has an element in at least half its sets.

    **Shared midpoint:** [AffineCoverRankTwo](../problems/entries/c/5/covering-all-but-k-points-with-affine-subspaces--5b0fb4f55882/AffineCoverRankTwo.lean) (flat_iff_card_and_displacements, four_point_flat_gate): Binary flats characterized by cardinality and displacement closure; four-point gate.

    **Remaining gate:** Union is OR, not affine XOR. Binary flat closure is not a union-closed frequency theorem.

    [catalog](https://lefttosolve.com/p/UnionClosed.union_closed) · [pinned Lean](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Wikipedia/UnionClosed.lean#L59)

- **[Vaught conjecture](../problems/entries/v/d/vaught-conjecture--deb576637aaf/README.md)]** · Open root · no demonstrated bridge

    **Original target:** At most countably many or continuum many isomorphism classes.

    **Shared midpoint:** No demonstrated existing affine bridge.

    **Remaining gate:** Isomorphism is not generally affine; no demonstrated bridge to the model-spectrum dichotomy.

    [catalog](https://lefttosolve.com/p/VaughtConjecture.vaught_conjecture) · [pinned Lean](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Wikipedia/VaughtConjecture.lean#L44)

- **[Evasiveness (Aanderaa–Karp–Rosenberg) conjecture](../problems/entries/e/4/evasiveness-aanderaakarprosenberg-conjecture--4e82496e4097/README.md)]** · Open root · direct operation

    **Original target:** Every correct decision tree for a nontrivial monotone property has worst depth n choose 2.

    **Shared midpoint:** [SignalYGraphBall](../../../verification/mathlib/SignalYGraphBall.lean) (budget_monotone, translate_ball_iff): Budget monotonicity and translation equivalence for additive balls.; [AffineCoverRankTwo](../problems/entries/c/5/covering-all-but-k-points-with-affine-subspaces--5b0fb4f55882/AffineCoverRankTwo.lean) (flat_iff_card_and_displacements, four_point_flat_gate): Binary flats characterized by cardinality and displacement closure; four-point gate.

    **Remaining gate:** Exact edge/incidence bookkeeping does not imply the adversarial decision-tree lower bound.

    [catalog](https://lefttosolve.com/p/wpc-evasiveness-conjecture) · [pinned Lean](https://github.com/lefttosolve2/open-math-agents/blob/3211839da681b6e2eb741bb15065194e640d95f4/statements/wpc-evasiveness-conjecture.lean)

- **[GNRS conjecture](../problems/entries/g/b/gnrs-conjecture--bbb03acc1e1e/README.md)]** · Open root · mixed structure

    **Original target:** Uniform bounded distortion for every connected graph in the family.

    **Shared midpoint:** [SignalYGraphBall](../../../verification/mathlib/SignalYGraphBall.lean) (budget_monotone, translate_ball_iff): Budget monotonicity and translation equivalence for additive balls.; [ConvexActionUniformity](../problems/entries/a/9/affine-endomaps-and-isometries-of-convex-bodies--96b6496f337e/ConvexActionUniformity.lean) (uniformity_necessary, separated_pairs_obstruction): Continuous injective isometric realization of compact actions forces equicontinuity.

    **Remaining gate:** Exact translation-ball geometry or compact-action isometry does not guarantee a uniformly bounded ℓ¹ distortion embedding.

    [catalog](https://lefttosolve.com/p/wp-gnrs-conjecture) · [pinned Lean](https://github.com/lefttosolve2/open-math-agents/blob/3211839da681b6e2eb741bb15065194e640d95f4/statements/wp-gnrs-conjecture.lean)

- **[List edge-colouring conjecture](../problems/entries/l/f/list-edge-colouring-conjecture--f4e130317a67/README.md)]** · Open root · direct operation

    **Original target:** For all loopless finite multigraphs, lists of chromatic-index size admit proper edge coloring.

    **Shared midpoint:** [AffineCoverRankTwo](../problems/entries/c/5/covering-all-but-k-points-with-affine-subspaces--5b0fb4f55882/AffineCoverRankTwo.lean) (flat_iff_card_and_displacements, four_point_flat_gate): Binary flats characterized by cardinality and displacement closure; four-point gate.; [SignalYGraphBall](../../../verification/mathlib/SignalYGraphBall.lean) (budget_monotone, translate_ball_iff): Budget monotonicity and translation equivalence for additive balls.

    **Remaining gate:** Incidence and exact membership accounting do not construct a globally compatible coloring.

    [catalog](https://lefttosolve.com/p/wpc-list-edge-colouring-conjecture) · [pinned Lean](https://github.com/lefttosolve2/open-math-agents/blob/3211839da681b6e2eb741bb15065194e640d95f4/statements/wpc-list-edge-colouring-conjecture.lean)

- **[Lovász's conjecture (1970).](../problems/entries/l/7/lovasz-s-conjecture-1970--7ddbe16672ae/README.md)]** · Open root · direct operation

    **Original target:** Hamiltonian path visits each original vertex exactly once.

    **Shared midpoint:** [SignalYGraphBall](../../../verification/mathlib/SignalYGraphBall.lean) (budget_monotone, translate_ball_iff): Budget monotonicity and translation equivalence for additive balls.; [ConvexActionUniformity](../problems/entries/a/9/affine-endomaps-and-isometries-of-convex-bodies--96b6496f337e/ConvexActionUniformity.lean) (uniformity_necessary, separated_pairs_obstruction): Continuous injective isometric realization of compact actions forces equicontinuity.

    **Remaining gate:** Connectivity and exact balls give reach, not a spanning path without repetition.

    [catalog](https://lefttosolve.com/p/LovaszConjecture.lovasz_conjecture) · [pinned Lean](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Wikipedia/LovaszConjecture.lean#L60)

- **[Vizing's conjecture (1968).](../problems/entries/v/4/vizing-s-conjecture-1968--493970c8c229/README.md)]** · Open root · direct operation

    **Original target:** Domination number of product at least product of factors’ domination numbers.

    **Shared midpoint:** [SignalYGraphBall](../../../verification/mathlib/SignalYGraphBall.lean) (budget_monotone, translate_ball_iff): Budget monotonicity and translation equivalence for additive balls.; [AffineCoverRankTwo](../problems/entries/c/5/covering-all-but-k-points-with-affine-subspaces--5b0fb4f55882/AffineCoverRankTwo.lean) (flat_iff_card_and_displacements, four_point_flat_gate): Binary flats characterized by cardinality and displacement closure; four-point gate.

    **Remaining gate:** Cover witnesses and coordinate projection do not prove the multiplicative domination bound. The staged product-slab counterexample falsifies projection-only domination, not the conjecture; see the [critical-product step](https://lefttosolve.com/p/VizingConjecture.vizing_conjecture.R1.H2.R1.H3.R1.H2).

    [catalog](https://lefttosolve.com/p/VizingConjecture.vizing_conjecture) · [pinned Lean](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Wikipedia/VizingConjecture.lean#L49)

</details>

<details markdown="1">
<summary>Additive relations and spectral counts · 12 questions</summary>

- **[The Birch and Swinnerton-Dyer (BSD) Conjecture — weakBSD](../problems/entries/t/9/the-birch-and-swinnerton-dyer-bsd-conjecture-wea--9b59c70762d1/README.md)]** · Open root · mixed structure

    **Original target:** Rational Mordell–Weil rank equals order of vanishing at s=1.

    **Shared midpoint:** [SetspaceGramMatrix](../../../verification/mathlib/SetspaceGramMatrix.lean) (matrix_symm, matrix_quadratic): Symmetry and nonnegative quadratic form of the constructed Gram matrix.; [SetspaceGramSpectral](../../../verification/mathlib/SetspaceGramSpectral.lean) (hermitian, diagonal_recover): Hermitian property and diagonal recovery for the constructed matrix.; [ExactGroupCommutator](../../../SignalY/ExactGroupCommutator.lean) (diff_common_add, group_displacement_level): Common-shift displacement and group commutator filtration in the modeled carrier.

    **Remaining gate:** Finite rank and group displacement do not link rational points to analytic vanishing.

    [catalog](https://lefttosolve.com/p/WeierstrassCurve.Affine.Rat.weakBSD) · [pinned Lean](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Millennium/BSD.lean#L113)

- **[Yang–Mills existence and mass gap](../problems/entries/y/8/yangmills-existence-and-mass-gap--8b5e8701af2d/README.md)]** · Open root · mixed structure

    **Original target:** Construct the stipulated quantum field for every compact simple gauge group with positive mass gap.

    **Shared midpoint:** [SetspaceGramMatrix](../../../verification/mathlib/SetspaceGramMatrix.lean) (matrix_symm, matrix_quadratic): Symmetry and nonnegative quadratic form of the constructed Gram matrix.; [SetspaceGramSpectral](../../../verification/mathlib/SetspaceGramSpectral.lean) (hermitian, diagonal_recover): Hermitian property and diagonal recovery for the constructed matrix.; [AtomicConservation](../../../SignalY/AtomicConservation.lean) (charge_conserved, nuclei_preserved): Modeled finite charge and nuclei conservation.

    **Remaining gate:** Finite positive semidefinite matrices and conservation laws do not construct a continuum quantum field or establish the gap.

    [catalog](https://lefttosolve.com/p/wpc-yang-mills-existence-and-mass-gap) · [pinned Lean](https://github.com/lefttosolve2/open-math-agents/blob/3211839da681b6e2eb741bb15065194e640d95f4/statements/wpc-yang-mills-existence-and-mass-gap.lean)

- **[Friedgut–Kalai entropy–influence conjecture](../problems/entries/f/9/friedgutkalai-entropyinfluence-conjecture--95c5aeed29fa/README.md)]** · Open root · direct operation

    **Original target:** Spectral entropy bounded by a universal constant times influence.

    **Shared midpoint:** [TernarySpectrumQuotient](../problems/entries/h/7/how-is-the-structure-of-spectrum-in-cap-sets-wit--78f44589a70c/TernarySpectrumQuotient.lean) (quotient_rank, quotientCharacter_injective, factors_iff): Exact ternary frequency quotient rank and character recovery.

    **Remaining gate:** Ternary character quotients preserve labels and rank, not the binary entropy–influence inequality. The live [within-level entropy step](https://lefttosolve.com/p/wpc-entropy-influence-conjecture.R1.H2) remains open; entropy of levels is already proved upstream.

    [catalog](https://lefttosolve.com/p/wpc-entropy-influence-conjecture) · [pinned Lean](https://github.com/lefttosolve2/open-math-agents/blob/3211839da681b6e2eb741bb15065194e640d95f4/statements/wpc-entropy-influence-conjecture.lean)

- **[Hadamard's conjecture](../problems/entries/h/8/hadamard-s-conjecture--89ca2ff798ce/README.md)]** · Open root · direct operation

    **Original target:** At every order 4k, entries ±1 and pairwise row inner products zero, with squared norm 4k.

    **Shared midpoint:** [SetspaceGramMatrix](../../../verification/mathlib/SetspaceGramMatrix.lean) (matrix_symm, matrix_quadratic): Symmetry and nonnegative quadratic form of the constructed Gram matrix.; [SetspaceGramSpectral](../../../verification/mathlib/SetspaceGramSpectral.lean) (hermitian, diagonal_recover): Hermitian property and diagonal recovery for the constructed matrix.

    **Remaining gate:** Gram positivity and symmetry are available; existence of an orthogonal sign matrix for every order is not. The earlier [signed correlation branch](https://lefttosolve.com/p/Hadamard.HadamardConjecture.R2.H2.R1.H2) and the [balanced-block completion branch](https://lefttosolve.com/p/Hadamard.HadamardConjecture.R1.H3.R1.H3.R2.H2) are distinct. A row-support size of 2k and pair intersection k give sign orthogonality; constructing 4k−10 or 4k−9 actual rows with the required parity is not yet established.

    [catalog](https://lefttosolve.com/p/Hadamard.HadamardConjecture) · [pinned Lean](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Wikipedia/Hadamard.lean#L91)

- **[Log-rank conjecture](../problems/entries/l/2/log-rank-conjecture--2905ef89dbbc/README.md)]** · Open root · direct operation

    **Original target:** Deterministic communication cost polylogarithmic in real matrix rank.

    **Shared midpoint:** [AffineRankCertificate](../../../SignalY/AffineRankCertificate.lean) (scaled_exact, scaled_trivial_kernel): Exact scaled inverse and trivial kernel under its hypotheses.

    **Remaining gate:** Rank recovery is linear; protocol partition and communication-cost upper bound must be proved separately. The existing overlap-rank gate is exact; it does not imply the needed large monochromatic rectangles. The catalog's transfer step is already proved.

    [catalog](https://lefttosolve.com/p/wpc-log-rank-conjecture) · [pinned Lean](https://github.com/lefttosolve2/open-math-agents/blob/3211839da681b6e2eb741bb15065194e640d95f4/statements/wpc-log-rank-conjecture.lean)

- **[Quantum unique ergodicity conjecture](../problems/entries/q/6/quantum-unique-ergodicity-conjecture--67b23eae1dbd/README.md)]** · Open root · mixed structure

    **Original target:** Quantum unique ergodicity, an asymptotic microlocal distribution statement.

    **Shared midpoint:** [SetspaceGramMatrix](../../../verification/mathlib/SetspaceGramMatrix.lean) (matrix_symm, matrix_quadratic): Symmetry and nonnegative quadratic form of the constructed Gram matrix.; [SetspaceGramSpectral](../../../verification/mathlib/SetspaceGramSpectral.lean) (hermitian, diagonal_recover): Hermitian property and diagonal recovery for the constructed matrix.

    **Remaining gate:** Finite Gram and adjoint certificates do not establish high-energy equidistribution.

    [catalog](https://lefttosolve.com/p/wp-quantum-unique-ergodicity-conjecture) · [pinned Lean](https://github.com/lefttosolve2/open-math-agents/blob/3211839da681b6e2eb741bb15065194e640d95f4/statements/wp-quantum-unique-ergodicity-conjecture.lean)

- **[Generalized Ramanujan conjecture for GL(n)](../problems/entries/g/9/generalized-ramanujan-conjecture-for-gl-n--99d6bdc458d7/README.md)]** · Open root · mixed structure

    **Original target:** Temperedness in the stated places, for the specified automorphic family.

    **Shared midpoint:** [RamanujanIntake](../../../RamanujanIntake.lean) (pentagonal_affine, partition5_residue, partition5_exact): Pentagonal displacement and residue-five indices, not automorphic forms.; [SetspaceGramMatrix](../../../verification/mathlib/SetspaceGramMatrix.lean) (matrix_symm, matrix_quadratic): Symmetry and nonnegative quadratic form of the constructed Gram matrix.; [SetspaceGramSpectral](../../../verification/mathlib/SetspaceGramSpectral.lean) (hermitian, diagonal_recover): Hermitian property and diagonal recovery for the constructed matrix.

    **Remaining gate:** Classical Ramanujan identities share a name, not the conjecture. No automorphic temperedness bridge.

    [catalog](https://lefttosolve.com/p/wpc-generalized-ramanujan) · [pinned Lean](https://github.com/lefttosolve2/open-math-agents/blob/3211839da681b6e2eb741bb15065194e640d95f4/statements/wpc-generalized-ramanujan.lean)

- **[Online Boolean matrix–vector (OMv) conjecture](../problems/entries/o/9/online-boolean-matrixvector-omv-conjecture--9bb5c0d69823/README.md)]** · Open root · mixed structure

    **Original target:** Correct Boolean outputs; exclude a truly subcubic online algorithm under the stated model.

    **Shared midpoint:** [AffineRankCertificate](../../../SignalY/AffineRankCertificate.lean) (scaled_exact, scaled_trivial_kernel): Exact scaled inverse and trivial kernel under its hypotheses.; [SetspaceGramMatrix](../../../verification/mathlib/SetspaceGramMatrix.lean) (matrix_symm, matrix_quadratic): Symmetry and nonnegative quadratic form of the constructed Gram matrix.; [SetspaceGramSpectral](../../../verification/mathlib/SetspaceGramSpectral.lean) (hermitian, diagonal_recover): Hermitian property and diagonal recovery for the constructed matrix.

    **Remaining gate:** Boolean OR/AND is not field matrix multiplication; no word-RAM lower bound follows.

    [catalog](https://lefttosolve.com/p/wpc-omv-conjecture) · [pinned Lean](https://github.com/lefttosolve2/open-math-agents/blob/3211839da681b6e2eb741bb15065194e640d95f4/statements/wpc-omv-conjecture.lean)

- **[Chowla's Conjecture](../problems/entries/c/f/chowla-s-conjecture--f36db4e6603b/README.md)]** · Catalog labels known; scope unconfirmed · direct operation

    **Original target:** Unweighted Cesàro correlations tend to zero for each nonempty distinct-shift pattern.

    **Shared midpoint:** [SetspaceSpectral](../../../SignalY/SetspaceSpectral.lean) (telescope, root_power, norm_transfer): Finite algebraic series and conditional root/norm identities.; [SetspacePrime](../../../SignalY/SetspacePrime.lean) (least_irreducible, extend_closed): Least missing member of a closed multiplicative carrier is irreducible; closure extension.

    **Remaining gate:** Shared translation is genuine; no Liouville cancellation proof. Live catalog labels this known without a solution record; verify status and scope separately.

    [catalog](https://lefttosolve.com/p/ChowlaLiouvilleConjecture.chowla_liouville_conjecture) · [pinned Lean](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Wikipedia/ChowlaLiouvilleConjecture.lean#L57)

- **[Selberg's 1/4 conjecture](../problems/entries/s/1/selberg-s-1-4-conjecture--1cfddcae3267/README.md)]** · Open root · mixed structure

    **Original target:** Positive cusp eigenvalues at least 1/4.

    **Shared midpoint:** [SetspaceGramMatrix](../../../verification/mathlib/SetspaceGramMatrix.lean) (matrix_symm, matrix_quadratic): Symmetry and nonnegative quadratic form of the constructed Gram matrix.; [SetspaceGramSpectral](../../../verification/mathlib/SetspaceGramSpectral.lean) (hermitian, diagonal_recover): Hermitian property and diagonal recovery for the constructed matrix.; [SetspaceSpectral](../../../SignalY/SetspaceSpectral.lean) (telescope, root_power, norm_transfer): Finite algebraic series and conditional root/norm identities.

    **Remaining gate:** Finite matrix positivity and root identities are not a hyperbolic spectral lower bound.

    [catalog](https://lefttosolve.com/p/wp-selberg-s-1-4-conjecture) · [pinned Lean](https://github.com/lefttosolve2/open-math-agents/blob/3211839da681b6e2eb741bb15065194e640d95f4/statements/wp-selberg-s-1-4-conjecture.lean)

- **[Goldbach's conjecture](../problems/entries/g/f/goldbach-s-conjecture--f0632260ee99/README.md)]** · Open root · direct operation

    **Original target:** Actual prime membership at both endpoints for every even n>2.

    **Shared midpoint:** [ExactGroupCommutator](../../../SignalY/ExactGroupCommutator.lean) (diff_common_add, group_displacement_level): Common-shift displacement and group commutator filtration in the modeled carrier.; [SetspacePrime](../../../SignalY/SetspacePrime.lean) (least_irreducible, extend_closed): Least missing member of a closed multiplicative carrier is irreducible; closure extension.

    **Remaining gate:** Exact difference and least-missing irreducible lemma exist; neither guarantees a prime pair at every even displacement. H1 covers the finite range and H2 the complementary tail. H1 merged, H2 accepted locally and awaiting external review; frequency cancellation and other Goldbach obligations remain.

    [catalog](https://lefttosolve.com/p/GoldbachConjecture.goldbach) · [pinned Lean](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Wikipedia/GoldbachConjecture.lean#L36)

- **[Lehmer's Mahler measure problem](../problems/entries/l/d/lehmer-s-mahler-measure-problem--ddc345cf020a/README.md)]** · Open root · mixed structure

    **Original target:** Uniform positive gap of Mahler measure above 1.

    **Shared midpoint:** [SetspaceSpectral](../../../SignalY/SetspaceSpectral.lean) (telescope, root_power, norm_transfer): Finite algebraic series and conditional root/norm identities.

    **Remaining gate:** Root-power and norm-transfer identities do not establish a universal lower bound over all polynomials.

    [catalog](https://lefttosolve.com/p/LehmerMahlerMeasureProblem.lehmer_mahler_measure_problem) · [pinned Lean](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Wikipedia/LehmerMahlerMeasureProblem.lean#L58)

</details>

## Audit boundary

These placements reuse the previous full intake source comparison, with all 68 newly linked paths confirmed in the public repository at `13d9bd151526b327b0299ef176505d41ccf1da13`. The current public source register contains 793 distinct Lean source links; the earlier 835-source staged inventory and subsequent proof receipts remain separate. Eighteen relevant bodies were read in the midpoint rescan, not all 793 recompiled. A classification is not a theorem, an analogy is not a reduction, and a local checker receipt is not a merged proof.

The next checkpoint is Hadamard's actual balanced-block construction. If no new condition closes, retain the midpoint and move to another mapped problem rather than repeatedly proving it.
