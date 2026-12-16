# Folding an icosahedron into a C₆₀ buckyball

**Question.** Can the same Signal Y affine lock survive the fold from an icosahedron to a buckyball? **Yes, for the construction and movement checked here.** The result transports a chosen displacement through an affine fold and preserves it under a common translation. It does not say every bond in the cage has the same displacement.

## Construct the cage

Start with the twelve regular-icosahedron vertices with coordinates `(0, ±1, ±φ)`, `(±1, ±φ, 0)`, and `(±φ, 0, ±1)`, where `φ = (1 + √5)/2`. Lean stores each coordinate as the integer pair `(p,q)` for `p + qφ` and tests squared lengths using `φ² = φ + 1`. There is no floating-point tolerance in the graph.

Each **oriented** icosahedron edge `(u,v)` produces one carbon corner:
`F(u,v) = (2u + v)/3`, one third of the way from `u` to `v`. Lean stores the numerator `2u + v`. Reversing an edge gives its other new corner; the five corners near each old vertex form a pentagon. Each original triangle becomes a hexagon.

| Checked cage property | Result |
| --- | ---: |
| Distinct carbon corner addresses | 60 |
| Undirected bonds (180 directed bond records; each vertex has degree 3) | 90 |
| Pentagonal face cycles | 12 |
| Hexagonal face cycles | 20 |
| Listed face incidences per bond | 2 |

This is the [ideal truncated-icosahedron model of C₆₀](https://www.nobelprize.org/uploads/2018/06/kroto-lecture.pdf#page=17), not a simulation of chemical bonding or a prediction of measured bond lengths.

## What the affine lock preserves

For two oriented edges `(u,v)` and `(x,y)`, define `A = F(u,v)` and `B = F(x,y)`. Their locked displacement is:

```text
B - A = [2(x - u) + (y - v)] / 3
F(u + t, v + t) = F(u,v) + t
(B + t) - (A + t) = B - A
```

The fold transports both original differences with weights two thirds and one third. Translating the entire source cage by the same vector translates both folded endpoints and preserves the resulting difference. In the scaled coordinates that Lean stores, the corresponding shift is `3t`. The proof also constructs this translation as an instance of the existing Signal Y `RecordedMove` type.

For example, the two new corners on the old edge from `(0,−1,−φ)` to `(0,1,−φ)` are `(0,−1/3,−φ)` and `(0,1/3,−φ)`. Their difference is `(0,2/3,0)`. Swap the two and it is `(0,−2/3,0)`, not the same vector. The whole cage can move with a specific lock intact; distinct bonds and directions need not share that lock.

## Where all three accounts enter

- **Affine:** The oriented edge determines an affine point; Lean checks how the fold transports displacement and how a common translation cancels.
- **Exact-subset:** The oriented source edge identifies a corner; the cage graph gives its permitted bond steps. The bounded search counts endpoints rather than treating every route as a new corner.
- **Residue-cylinder:** Project onto the first coordinate. The distinct corners `(0,−1/3,−φ)` and `(0,−1/3,+φ)` both read zero. The projected value alone cannot tell which corner was observed; the oriented-edge address distinguishes them.

The discrete ball around the first checked corner is a separate object from the cage itself:

| Maximum bonds from root | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Corners reached | 1 | 4 | 10 | 18 | 28 | 38 | 48 | 56 | 59 | 60 |

This finite cage saturates at 60 from the checked root. It does not put a cap on Signal Y discrete balls in other carriers.

## Replay and scope

The proof sources are [Buckyball.lean](verification/mathlib/Buckyball.lean) (exact cage and bounded graph reachability) and [BuckyballAffine.lean](verification/mathlib/BuckyballAffine.lean) (real-coordinate interpretation and the Signal Y move record). First compile the two prerequisites as in the [discrete-ball guide](BALL-GRAPH.md). Then, from `verification/mathlib` with the same `LEAN_PATH`:

```powershell
lake env lean --trust=0 -o .lake/graph-ball/Buckyball.olean Buckyball.lean
if ($LASTEXITCODE) { throw "Buckyball failed" }
lake env lean --trust=0 -o .lake/graph-ball/BuckyballAffine.olean BuckyballAffine.lean
```

This finite, standalone model checks the fold, the lock, the witness boundary, and concrete growth. It does not prove that affine continuity forces C₆₀ to form, nor certify every evolving graph, Rust implementation, or general Signal Y gate.
