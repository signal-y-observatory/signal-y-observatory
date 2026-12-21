# Affine map of the Left to Solve intake

Sort by the mathematical relationship first, not by the source of the question or the word “affine.”

For each problem, record **carrier → permitted move → fixed relationship → requested result**. Under a common shift the displacement stays fixed. Under an affine map with linear part M it becomes Mr; do not treat a lost coordinate or a new metric condition as preserved. Keep the original statement and the evidence for any correspondence.

For the reviewed problems and their checkpoints, open the [problem map](PROBLEMS.md).

## Relationships checked against the stated problems

| Affine family | What moves and what stays fixed | Keep these obligations separate |
| --- | --- | --- |
| Finite affine incidence and paired readings | In the prime-power model, cells are points (x,y) over a finite field. Two distinct slope readings determine the point: subtract the readings, recover y, then recover x. The incidence construction is reusable. | [Erdős 723](erdos-723/README.md) asks about full projective-plane incidence (our bounded route stops at order 10). [Erdős 724](erdos-724/README.md) asks how many orthogonal squares can be guaranteed at every sufficiently large order. The separate [three squares at order 10](https://lefttosolve.com/p/aist-three-mols-order-10) asks whether f(10) ≥ 3. Ruling out nine squares does not rule out three; even three at 10 would not prove the asymptotic guarantee. Reuse the construction, not the conclusion. |
| Finite affine configurations | Translate or change coordinates in a finite affine space. The equal-difference relation in a three-term progression survives every affine isomorphism. | [Cap set](https://lefttosolve.com/p/wp-cap-set) asks for the extremal size. [The spectrum question](https://lefttosolve.com/p/mo-201269) asks about the spectrum under an extra density assumption. Same affine input, different output. [General-position extensions](https://lefttosolve.com/p/mo-491610) add a different requirement on the flats created by a new point. The cap-set listing explicitly reports a refuted mistranslation, not a solution. |
| Lattice translation and affine equivalence | Translate a convex tile along its lattice; keep the tiling condition. An invertible affine map changes the tile and lattice together. | The two [parallelohedron](https://lefttosolve.com/p/wp-in-parallelohedron) and [Voronoi diagram](https://lefttosolve.com/p/wp-voronoi-diagram) listings describe the same source question. Their Lean statements use different representations. Keep both IDs and do not merge proof obligations until the hypotheses and conclusions match. |
| Affine action versus finer geometry | An affine map acts on plane sets; similarity is a stricter relation. A stabilizer describes maps fixing one set. | [Affine images of plane subsets](https://lefttosolve.com/p/mo-375339) asks more broadly about subsets similar to all their affine images. The listed Lean theorem concerns the parabola's stabilizer and its composition. Do not treat that theorem as a classification of every such set. |

## How to read the index

- **Reviewed relation:** an example above has an explicit mathematical link. This is not a claim that the two full problems are equivalent.
- **Unclassified:** no statement-level affine correspondence is recorded yet. This is not evidence that no affine treatment exists.
- An entry's proof lane is independent: research proof, first Lean statement, formalization of a known result, proof review, or warm-up. Named variants and parts retain their own IDs; a nested step is not another top-level problem.

Only merge two obligations after checking the original statements and proving the needed correspondence. When the same lemma serves different goals, link it in both places and prove it once.
