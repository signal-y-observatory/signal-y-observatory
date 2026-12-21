# Left to Solve

**Eventuality: nothing left to solve.**

The scope is the full mathematics intake from [Left to Solve](https://lefttosolve.com/board), fixed to a dated inventory. New entries belong to the next intake. The eventuality names the goal; it does not promise a route to every result.

## Constraints, preconditions, and success conditions

- **Constraints.** Work down the inventory one original problem at a time. Keep its source, exact statement, and hypotheses. Reuse an existing proof only where it matches. If we split a problem, keep the proof that the pieces cover the original and check the step that joins them again.
- **Preconditions.** Record the problem ID and statement revision. Check the source, accepted and pending work, and existing reductions. Name what is missing: a faithful statement, a proof or refutation, a Lean proof of a known result, or a link from a checked piece back to the original claim.
- **Success conditions.** Close a problem only when the record can lead back to its original question and show what resolves it. Formalization alone is not a solution. A true claim about one piece does not settle the whole. A blocked or pending item remains open. The intake is complete only when every entry is accounted for and none has an unresolved obligation.

Work at each checkpoint: pin the whole problem, check the parts, then check what follows when they rejoin. A reduction is a route into a problem, not another solved problem. Keep the reason a route stopped so the next pass can start there.

## Intake record

Use the [individual problem READMEs](problems/README.md) to resume a question without rewriting the rest of the inventory.

Start with [what still needs to be solved](PROBLEMS.md), grouped by the original questions and their shared affine structure. The [affine notes](AFFINE.md) give the corresponding moves and invariants. The [dated catalogue and proof-review snapshot](intake-2026-12-20/README.md) gives a per-ID inventory and separates research, formalization, and statement review from checked results. The catalogue is fully indexed; affine classification is only recorded where the original statement supports it.

| Problem | Checked here | Still open |
| --- | --- | --- |
| [Erdős 723, orders through 11](erdos-723/README.md) | Lean checks the four numbered A1 clause families and the conditional coverage theorem. | Parked, not closed: the concrete archive join and weight-16 and primitive weight-19 exclusions remain. |
| [Erdős 724, mutually orthogonal Latin squares](erdos-724/README.md) | Lean reduces the square-root question to orders that are not prime powers, using the accepted prime-power bound. | Prove a uniform square-root lower bound on the remaining orders. |

This directory is our working record. A proof checked here is not a submission to Left to Solve. Track local verification, submission, and acceptance separately. Nothing in this section has been submitted there.
