# A variant of the capset problem

## Original question

Fix an odd prime p. In a subset A of F_p^n, forbid three distinct points of A whose three pairwise midpoints all belong to A. Is there an exponential bound on the size of A with a base smaller than p?

The [original post](https://mathoverflow.net/questions/362228/a-variant-of-the-capset-problem) prints theta^p. The [pinned Lean statement](https://github.com/lefttosolve2/open-math-agents/blob/3211839da681b6e2eb741bb15065194e640d95f4/statements/mo-362228.lean) reads it as theta^n, with one theta chosen for each p before choosing n or A. The literal bound is false: {0,1}^n has size 2^n and contains no midpoint of two distinct members, since a differing coordinate gives 1/2, which is neither 0 nor 1.

## Affine shape

[Finite affine configurations](../../../../../finite-affine-configurations/README.md). A common translation preserves the three midpoint relations. The labeled midpoints recover the vertices when two is invertible. The Lean statement puts all six entries in A, but requires distinctness only among the three vertices. It does not require six different entries or affine independence.

This is not the ordinary cap condition. For example, {0,1,2} in F_5 contains a three-term progression, but not all three midpoints of its only vertex triple.

## Current checkpoint

The forbidden configuration matches the source. The conclusion matches the dimension-dependent reading, not the printed exponent. [Left to Solve](https://lefttosolve.com/p/mo-362228) reports acceptance of the [pinned proof](https://github.com/lefttosolve2/open-math-agents/blob/3211839da681b6e2eb741bb15065194e640d95f4/proofs/mo-362228.lean) pending review. The proof bounds the neighbors in the midpoint graph by an ordinary progression-free bound, then averages over affine maps. Independent replay passed with Lean 4.33.1 at trust level zero and mathlib revision 0df444a360eaa60ab8c11dca51a86af692955474. The pinned statement and proof were replayed without edits. The statement stub has a sorry; the checked OMA.solution does not depend on it. Its reported axioms are propext, Classical.choice, and Quot.sound. This is not a novelty finding or a proof of the printed theta^p claim.

[BinaryCube.lean](BinaryCube.lean) checks the literal reading separately. In characteristic three a differing binary coordinate has midpoint 2. Thus two members with a midpoint in the cube must be equal, which rules out the forbidden triple. The cube has exactly 2^n points and exceeds any fixed real bound in some dimension. In particular the printed theta^3 bound fails. Checked in Lean 4.33.1 at trust level zero; the conclusion uses only propext, Classical.choice, and Quot.sound.

## Next checkpoint

This box is closed for the two readings above. The dimension-dependent reading was replayed; the printed reading is false. No optimal exponential base is claimed.

Nothing submitted to Left to Solve.
