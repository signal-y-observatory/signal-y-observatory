# Signal Y §7.334: third-center correspondence

On the manuscript's concrete mixed-exponent row-residue carrier, the third group center and the third Lie center agree. This holds for every prime, including 2. The Lean statements use a nonzero integer base p, positive row exponents, admitted matrices, and an inverse-series depth satisfying a_i ≤ d+1 for every row. They include the empty carrier.

With K the first two-sided annihilator and J₂ the set whose left and right products with any admitted movement land in K, the common test for an admitted N is:

```text
For every admitted X: [N,X] belongs to J₂.
```

## How the proof closes the gap

1. Lock the affine difference D = [N,X] = (I+N)(I+X) − (I+X)(I+N) and keep the order of Q = (I+X)(I+N). The group discrepancy C satisfies CQ ≡ D at the original row moduli.
2. The second-center decomposition is S+J₂. Transporting C = sI + H through Q gives the exact group test D−sQ ∈ J₂. The Lie test is D−sI ∈ J₂. Multiplication by an admitted unit preserves and reflects J₂; that does not mean sQ may be replaced by sI without proof.
3. Anchor any maximal-exponent slot m, with M = a_m. In J₂, its diagonal is divisible by p^(M−2), using natural-number subtraction. Diagonal elementary probes have zero diagonal difference and force the retained off-diagonal coefficients to the required precision. Then each off-diagonal probe has a maximal-slot diagonal divisible by the same power.
4. The maximal diagonal of Q has shape 1+pt. Cancel that unit at precision p^(M−2); the recovered scalar is in J₂. The final elementary sum recovers the same allowed return for each full X without changing the original row moduli.

The proof names are `third_centers_common_ordered_return` and `group_third_iff_lie_third` in `SignalY/ThirdCenterTransport.lean`. `scalar_correction_can_escape_J2` separately checks why the scalar correction cannot be discarded for an arbitrary scalar witness (p=2, exponents 5 and 4). This is not a counterexample to the third-center correspondence.

## Independent checks

- Lean: `lake build Verify StandaloneVerification`. 599 build jobs passed. The new equality reports only `propext`, `Classical.choice`, and `Quot.sound`; no admissions or native-test dependency.
- Rust: `cargo test --locked --release`. 169 passed, none failed or ignored. The eight-carrier transport test checks 10,916 matrices and 177,572 paired returns; the existing twelve manuscript carriers now assert correspondence rather than only printing the result. A separate mixed-exponent example exhibits an actual nonzero third nested return, so the result is not a claim that every admitted matrix lies in the third center.

This does not prove equality at arbitrary depth, establish a formal Rust refinement, or replace the published PDF.
