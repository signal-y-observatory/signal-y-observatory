# Signal Y §7.334: correspondence at every depth

**Theorem.** The group and Lie upper central sequences agree at every natural-number depth on the concrete Signal Y mixed-exponent row-residue carrier. This is uniform in the finite dimension, exponents, and prime, including 2. The Lean theorem is slightly more general: it accepts any nonzero integral base p. The auxiliary inverse-series depth d satisfies a_i ≤ d+1 for all rows; it is independent of the central-series depth k.

For an admitted matrix N, at every k ≥ 0 the common layer k+1 consists of those N for which every admitted X has [N,X] in J_k. The same layer is exactly S+J_{k+1} on the admitted carrier, with S the invisible scalar matrices. The scalar witness is recovered from any maximal-exponent diagonal slot. The Lean binding theorem identifies the recursive tests with the previous first-, second-, and third-layer definitions.

## Exact annihilator at all layers

J_0 is the zero residue class. In J_{k+1} both ordered products with every admitted test belong to J_k. Let h(j) be the number of **distinct occupied exponent levels** strictly above the source exponent a_j. With truncated natural-number subtraction,

```text
H ∈ J_k  iff  p^(a_i − (k − h(j))) divides H_ij for every destination i and source j.
```

The coefficient cost of an elementary test from j to i is max(0,a_i+1−a_j). A right probe of the next occupied exponent has cost zero; at the maximal exponent, a diagonal probe costs one. These choices attain the threshold. The reverse implication separately checks both left and right products and then sums them. Repeated exponents do not add free steps. Gaps in the integer exponents do not create unoccupied test directions.

## Why the group and Lie inductions agree

1. Lock D = [N,X] and Q = (I+X)(I+N); the group discrepancy C obeys CQ ≡ D at the original residue precision. Right multiplication by Q preserves and reflects J_k, by the checked inverse-series identity.
2. If C decomposes as sI plus a J_k remainder, transport the scalar as sQ, not sI. Conversely, a Lie scalar remainder starts with sI. The factor is not discarded before its precision has been proved.
3. At a maximal diagonal slot m of exponent M, the annihilator threshold is p^(M−k). Diagonal elementary probes first force the off-diagonal coefficients of N to the required precision. Every elementary commutator then has its maximal diagonal divisible by p^(M−k). The maximal diagonal of Q is 1+pt; cancel it to prove the scalar is already in J_k. The finite elementary sum passes this common return condition to every X.
4. The common return condition in layer k+1 recovers S+J_{k+1}. Along the diagonal, the coefficient differences are passed from each exponent level to the next occupied level, up to the maximal anchor. Off the diagonal, a single ordered return reads the retained coefficient. This feeds the next layer without assuming it.

The two layers contain the whole admitted carrier by k = M (an upper bound, not always the exact first saturation layer). The result is about the manuscript's concrete carrier, not all nilpotent associative rings or a general theorem that group and Lie constructions coincide.

## Verification

- Core Lean entry point: `lake build Verify StandaloneVerification`, 603 build jobs passed. The axiom receipts list only `propext`, `Classical.choice`, and `Quot.sound`.
- Main theorem: `SignalY.AllDepthCenter.group_iff_lie_all_depths`.
- Joint invariant: `SignalY.AllDepthCenter.joint_layer_and_scalar`; precision: `SignalY.AllDepthAnnihilator.annihilator_exact_all_depths`.
- Low-depth binding and saturation: `low_depth_binding` and `layers_saturate`.
- Rust reference checks: `cargo test --locked --release`, 170 passed, zero failed or ignored. Eight carriers cover 32 positive carrier-depth checks and 378,432 matrix-layer memberships, including two strict center expansions at depth 4 or later. For each larger bounded carrier, explicit reachability validates that the checked elementary group units generate the entire carrier; the small carriers also compare against direct all-pairs group checks. The reference independently tests the coordinate formula, common return gate, scalar decomposition, and actual growth beyond layer three.

This checkpoint does not change the released PDF, establish formal Rust refinement, or introduce a new proof calculus.
