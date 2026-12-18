# Broadcast erasures with public feedback: the symmetric family

This extends the matched and independent erasure examples in [the fixed-mask comparison](BROADCAST-ERASURE-FEEDBACK.md). Keep the same input `(a,b,c,d)`: receiver 1 always gets bit `a`, receiver 2 always gets bit `b`, either may get bit `c`, and neither observes `d`. The two delivery flags are revealed publicly after each use. They are independent of the input, independent over time, and not known to the sender before the use. The receivers decode separate private messages.

Let **p** be the probability that a given receiver gets c, the same for both receivers. Let **q** be the probability that at least one gets it. Assume 0 < p ≤ 1 and p ≤ q ≤ min(2p,1). The four joint outcomes have probabilities: both 2p−q, only receiver 1 q−p, only receiver 2 q−p, neither 1−q.

The exact private sum capacity with public causal feedback is **2 + 2pq/(p+q)** bits per use. If p=0, it is 2. For p>0 the formula strictly increases with q: fewer joint misses make feedback more useful. At fixed p=1/2:

| Erasures | q | No feedback, separate decoders | Public feedback, separate decoders | Pooled outputs |
|---|---:|---:|---:|---:|
| Matched | 1/2 | 5/2 | 5/2 | 5/2 |
| Independent | 3/4 | 5/2 | 13/5 | 11/4 |
| Exactly one receiver gets c | 1 | 5/2 | 8/3 | 3 |

## What the projection preserves

For any fixed flag pair, each observation keeps selected binary coordinates plus an erasure marker. On the coordinates kept, the difference of two inputs projects to the difference of their observations. A common binary shift does not change the original difference. The marker says what was dropped; it does not reveal the dropped bit. The earlier public flags and the deterministic coding schedule identify each queued bit. Its value is available to the receiver that actually heard it, not inferred from the flag. That is the evidence that permits the later XOR to be reversed. Coordinate d remains invisible throughout and is not needed for coding.

## Achievability

Send one clean private bit to each receiver every use. For the shared coordinate c, take m bits for each receiver. Send each until someone receives it; this phase takes 2m/q + o(m) uses with probability approaching one. A delivery to the wrong receiver only happens with conditional probability (q−p)/q, yielding m(q−p)/q + o(m) queued bits per receiver. Pair the two queue heads and send their XOR. Each receiver knows the other head from the earlier one-sided reception, so a successful delivery clears its own head. If an opposite queue is empty, send the remaining head uncoded. The time to clear both queues is m(q−p)/(qp) + o(m) with probability approaching one: each nonempty queue is served at its own rate p, and both can be served in one use. These estimates follow from the law of large numbers for geometric waiting times and delivery counts; a fixed block with positive slack has vanishing overflow probability. The two phases cost m(1/p+1/q) + o(m) uses for 2m shared-coordinate bits. Thus the joint private rate is 2 + 2pq/(p+q). The shared-coordinate queue is the usual two-user packet-erasure coding argument; see [Wang](https://arxiv.org/abs/1010.2436).

## Converse

Give receiver 2 both observations, including the flags. This physically degrades the channel from receiver 2 to receiver 1, and even full causal output feedback does not enlarge this genie-aided region ([El Gamal](https://isl.stanford.edu/groups/elgamal/abbas_publications/C001.pdf#page=1)). For some auxiliary U independent of the current delivery flags, the two bounds are
`R1 ≤ I(U;a) + p I(U;c|a)` and
`R2 ≤ H(a,b|U) + q H(c|a,b,U)`.
Weight the first by q and the second by p. The clean-bit terms cost at most q+p: use q≥p, I(U;a)=H(a)−H(a|U), and H(b|a,U)≤1. The shared-bit terms cost at most pq: I(U;c|a)+H(c|a,b,U)≤H(c|a)≤1. Hence qR1+pR2≤p+q+pq. Giving receiver 1 both readings instead gives pR1+qR2≤p+q+pq. Adding proves the stated sum bound.

With no feedback, each separate decoder has a clean bit and a rate-p erasure bit. Any extra public flags can be simulated from its own flags because the input does not adapt. Separate decoding therefore cannot depend on the joint coupling; the matched case is bounded by the pooled cut 2+p, and time-sharing the shared erasure code attains it. Pooling both outputs instead yields two clean bits and one rate-q erasure bit, hence 2+q.

The separate [finite repair](BROADCAST-FINITE-REPAIR.md) and [finite round](BROADCAST-FINITE-ROUND.md) proofs check decoding and resumption over arbitrary finite traces, not the asymptotic rate or converse.

## What Lean checks

[`BroadcastFeedbackFamily.lean`](verification/mathlib/BroadcastFeedbackFamily.lean) checks finite mask-count bounds, the addition of the two converse inequalities, the two-phase arithmetic, exact feedback-gain and pooling-gap identities, strict gain when the one-sided probability is positive, strict increase at fixed p as q increases, and the three numerical cases. The coding argument, asymptotic estimates, and entropy converse above are not formalized in this file.

```sh
lean --trust=0 verification/mathlib/BroadcastFeedbackFamily.lean
```

All nine declarations passed on Lean 4.36.0 at trust level zero. The axiom reports contain only standard Lean axioms.
