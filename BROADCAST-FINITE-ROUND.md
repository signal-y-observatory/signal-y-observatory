# Broadcast feedback: the whole finite shared-bit round

Lean source: [`BroadcastFiniteRound.lean`](verification/mathlib/BroadcastFiniteRound.lean).

[`BroadcastFiniteRepair.lean`](verification/mathlib/BroadcastFiniteRepair.lean) [proves queue repair](BROADCAST-FINITE-REPAIR.md). This extension, `BroadcastFiniteRound.lean`, puts directly delivered packets and repaired packets back in their original positions. This concerns the shared erasure coordinate in the [Signal Y broadcast example](BROADCAST-FEEDBACK-FAMILY.md). The two private, unerased coordinates are not part of the repair.

## What the reconstruction uses

The schedule carries each original tag and one of three statuses: directly heard by the intended receiver, overheard only by the other receiver and queued for repair, or unheard during the given fresh attempts. Reassembly reads the schedule and two local streams of receipts. It does not read the original source values. It compares each supplied tag with the scheduled tag and leaves a slot empty when no matching receipt is available.

Lean proves that, for arbitrary finite attempt records and repair acknowledgments, every filled position contains the original packet and every still-unheard or unrepaired position stays empty. It also proves the exact completion condition for each receiver:

1. Each fresh packet was heard by at least one receiver before repair.
2. There were at least as many successful repair deliveries to the intended receiver as there were packets in its repair queue.

The repair pause theorem says that running a suffix from the retained queues and appending only its new receipts gives exactly the same result as one uninterrupted run. It does not retransmit a packet already accounted for and does not fill a slot left unheard in the fresh phase.

## Checked replay

Receiver 1 sends three tagged bits. Tag 0 is overheard only, tag 1 arrives directly, and tag 2 is heard by neither receiver. Receiver 2's tag 3 arrives directly and tag 4 is overheard only.

| Tag | After repair reaches receiver 1 only | After resume reaches receiver 2 |
| --- | --- | --- |
| 0 | 1 | 1 |
| 1 | 0 | 0 |
| 2 | Unheard | Unheard |
| 3 | 0 | 0 |
| 4 | Queued | 1 |

Neither a matching tag nor simulated feedback authenticates a value. Correctness assumes authentic local receipts and a common public schedule. The model takes the per-packet fresh-attempt records and repair trace as inputs; it does not prove the probability of those traces, an asymptotic rate, or a capacity converse.

## Replay

Use Lean 4.36.0. From the repository root:

```sh
cd verification/mathlib
lean --trust=0 -o BroadcastFiniteRepair.olean BroadcastFiniteRepair.lean
LEAN_PATH=. lean --trust=0 BroadcastFiniteRound.lean
```

On PowerShell, set `$env:LEAN_PATH = "."` before the second Lean command.
