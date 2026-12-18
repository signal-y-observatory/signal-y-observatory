# Broadcast feedback: exact recovery over a finite trace

Lean source: [`BroadcastFiniteRepair.lean`](verification/mathlib/BroadcastFiniteRepair.lean).

This fills a gap between the single-use XOR check in [BroadcastErasureFeedback.lean](verification/mathlib/BroadcastErasureFeedback.lean) and the rate arithmetic in the [symmetric feedback example](BROADCAST-FEEDBACK-FAMILY.md). It formalizes finite correctness for the repair step of the known two-receiver packet-erasure scheme, not a new capacity formula.

## What Lean checks

1. Send a tagged bit until someone receives it. Neither receiver getting it means retry. If its intended receiver misses and only the other receiver gets it, queue the bit for repair. The phase-one lemma ties every queued bit to the matching earlier observation, not to a flag alone.
2. In a repair slot, send the XOR of the two pending heads. A receiver uses only its received XOR and the opposite head's bit, which it heard during phase one. A missing receipt or a receipt with a different tag produces no decoded value. If only one queue is nonempty, send that head uncoded.
3. For any finite sequence of erasures and any initial queues with those receipts, each receiver recovers exactly the prefix of its own queue covered by its successful receptions. The untouched suffix stays pending. If a receiver has at least as many successful receptions as queued bits, that queue drains. Both queues can drain independently.

The transmission is chosen before the current acknowledgments. They determine which queues advance afterward; they do not tell either receiver a bit it did not hear. The public schedule is assumed to identify the intended head tags. A tag is an address, not authentication: the file also checks that substituting the wrong side value under the correct tag can flip the decode.

## Five-slot checked replay

The first-phase attempts supply receiver 1's pending bits `0:1, 1:0` and receiver 2's pending bits `2:1, 3:1, 4:0`. In the proof these come from explicit earlier one-sided receptions. A directly delivered bit and a still-undelivered bit do not enter either repair queue.

| Repair slot | Wire bit | Who receives it | Newly recovered |
| --- | --- | --- | --- |
| 1 | 0, XOR | Neither | None |
| 2 | 0, XOR | Receiver 1 | `0:1` |
| 3 | 1, XOR | Receiver 2 | `2:1` |
| 4 | 1, XOR | Both | `1:0` and `3:1` |
| 5 | 0, uncoded | Receiver 2 | `4:0` |

The result carries each original tag and value, including two distinct packets with the same value.

## Scope and replay

The exact prefix theorem quantifies over arbitrary finite traces, including all misses, one-sided delivery, uneven queues, and runs that stop early. It does not prove how likely those traces are, the asymptotic achievable rate, the capacity converse, schedule synchronization over an unreliable feedback link, or security against a forged receipt. For the classical packet-erasure setting see [Wang](https://arxiv.org/abs/1010.2436).

```sh
lean --trust=0 verification/mathlib/BroadcastFiniteRepair.lean
```
Verified in Lean 4.36.0. The included log reports the declarations and their axiom dependencies.
