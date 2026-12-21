# Volume lower bound for intersecting ℓ¹ balls

Let two open ℓ¹ balls in ℝⁿ, with n ≥ 1, have common radius R and center distance d < 2R. Let r = R − d/2. Their intersection has Lebesgue volume at least (2r/n)ⁿ.

Center an open cube of side 2r/n at the midpoint. Its points have ℓ¹ distance strictly less than r from the midpoint, which is distance d/2 from each center. Both ball inequalities follow by the triangle inequality. The coordinate cube has volume (2r/n)ⁿ, giving the claimed lower bound by measure monotonicity.

[Lean](L1VolumeBound.lean) checks this volume statement, not merely that the balls share a point. It uses product Lebesgue measure and reports only the standard axioms under trust level zero. The original asks for a lower bound; this is one answer, not a claim that the bound is sharp. The closed-ball result follows from inclusion of the open balls.

[Original question](https://mathoverflow.net/questions/345785)
