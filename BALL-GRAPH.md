# Signal Y Discrete Balls

A discrete ball is the bounded set of anchors reachable from a starting anchor under a fixed affine relation. Fix `B - A = r`. At anchor `a`, the locked pair is `(a, a + r)`. A step `s` adds `s` to both entries, leaving the difference `r`. Choose a start `a₀`, a finite set of permitted steps `S`, and a budget `t`. The ball `Ball_t(a₀)` contains exactly the anchors reachable by at most `t` permitted steps, including the empty walk. Require `S = −S` for an undirected movement graph.

## Watch it expand

Signed unit steps in the integer plane. Each number is the first radius at which that anchor enters. `A` marks the start.

```text
            2
          2 1 2
        2 1 A 1 2
          2 1 2
            2

 radius        0    1    2    3
 integer       1    5   13   25
 mod 3         1    5    9    9
```

**Why nine?** There are three residues per axis and two axes, making `3 × 3 = 9` addresses. The four axis points take one step, and the four off-axis points take two. Together with the origin, that fills the plane at radius 2. See the [worked explanation](README-TECHNICAL.md#one-ball-two-movement-rules).

The point `(2,0)` needs two integer moves. After reduction mod 3 it has the address of `(−1,0)`, just one move away. The shorter projected route does not identify the original walk. Adding a ternary axis triples the full finite-stage carrier; nine is only the plane’s cap. See [how rank or radius keeps growing](README-TECHNICAL.md#how-the-construction-keeps-going).

## Where the pieces live

| Piece | README and existing Lean | Focused discrete-ball checks |
| --- | --- | --- |
| Affine lock | [Construction](README-TECHNICAL.md#build-a-ball-around-a-locked-relation); [`movementPair_displacement`](SignalY/AffineTranslationMovement.lean) | `pair_keeps_lock`, `translate_ball_iff` |
| Exact path and membership | [Admission rule](README-TECHNICAL.md#build-a-ball-around-a-locked-relation); [`path_source_iff`](SignalY/AffinePathWitness.lean) | `ball_walk_iff`, `anchor_in_ball`, `admitted_three_accounts` |
| Residue and recovery | [Stable versus changing](README-TECHNICAL.md#what-stays-stable-and-what-transforms); [`reach_project`](AuditAffineBalancedGrowth.lean) | `recorded_projection`, `residue_injective_recovery`, `mod_three_ambiguous_anchor` |
| Expansion | [Two movement rules](README-TECHNICAL.md#one-ball-two-movement-rules) | `budget_monotone`, `extra_moves_keep_reach` and checked rank-two counts |

[NeighborhoodGrowth.lean](verification/mathlib/NeighborhoodGrowth.lean) checks bounded walks and the two growth traces. [SignalYGraphBall.lean](verification/mathlib/SignalYGraphBall.lean) binds an exact word, the locked pair, and the projected reading. Membership in a residue fiber establishes only that a witness **could** exist. To record an admission, retain the actual word and verify its endpoint and residue; the projected reading alone can still be ambiguous.

These standalone Lean checks cover the specified additive movement model. They do not certify every Signal Y gate, evolving graph, or Rust implementation. A discrete ball is a graph-distance ball, distinct from an affine flat and from a geometric ball-intersection graph.

## Replay the proofs

From `verification/mathlib`, using the repo’s pinned Lean and Mathlib (PowerShell):

```powershell
New-Item -Force -ItemType Directory .lake/graph-ball | Out-Null
$env:LEAN_PATH = (Resolve-Path .lake/graph-ball).Path
lake env lean --trust=0 -o .lake/graph-ball/NeighborhoodGrowth.olean NeighborhoodGrowth.lean
if ($LASTEXITCODE) { throw "NeighborhoodGrowth failed" }
lake env lean --trust=0 -o .lake/graph-ball/SignalYGraphBall.olean SignalYGraphBall.lean
```

For a different geometry with the same affine lock, see the [Buckyball case study](BUCKYBALL.md).
