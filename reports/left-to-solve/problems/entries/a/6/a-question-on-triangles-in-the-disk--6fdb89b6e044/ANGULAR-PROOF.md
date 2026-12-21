# The angle bound for a triangle in the unit disk

[Original question (MathOverflow 344268)](https://mathoverflow.net/questions/344268/a-question-on-triangles-in-the-disk)

Let a and b be in the open unit disk with nonnegative real parts. For any z in the convex hull of a, b, and 1, other than 1, the ratio |arg z|/(1 − |z|) is at most the larger endpoint ratio. Use the principal argument, with arg 0 = 0. The anchor 1 is omitted because its denominator vanishes. Non-collinearity is not needed.

## Proof

Let k be the larger endpoint ratio. The condition is k|z| + |arg z| ≤ k. Check the two signed scores k|z| ± arg z separately.

On a straight segment z(t) = a + tv in the open right half-plane, multiply the derivative of either score by |z(t)|². The result is k|z(t)| times the real dot product of z(t) and v, plus a constant signed determinant. The radius-weighted dot product is nondecreasing: for any two points u, w on the line, Cauchy–Schwarz gives

    (|u|u − |w|w) · (u − w) ≥ (|u| + |w|)(|u| − |w|)² ≥ 0.

The scaled derivative cannot be positive at one point and negative at a later point. The mean-value theorem therefore rules out any value above both endpoints. The imaginary axis follows by continuity away from 0; a segment with endpoint 0 uses positive radial scaling, and a segment crossing 0 has at least one nonnegative signed endpoint score. Thus both signed sublevel conditions hold on convex combinations. They hold at 1 and the two endpoints, hence on the whole triangle. The open disk with the single boundary anchor adjoined is convex, so z ≠ 1 makes its denominator positive.

## Lean

[DiskAngle.lean](DiskAngle.lean) proves the original angular inequality as `DiskAngle.triangle_angle_ratio`. This is not the chord-length ratio mentioned as background in the question. Checked with Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`:

```sh
lake env lean --trust=0 -j1 DiskAngle.lean
```

The theorem reports only `propext`, `Classical.choice`, and `Quot.sound`.
