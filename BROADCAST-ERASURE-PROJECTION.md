# Affine broadcast projection with a noisy shared bit

This extends the [deterministic broadcast example](BROADCAST-PROJECTION.md). The two receivers still get independent noiseless private bits `a` and `b`. Both see the same shared bit `c` when it survives; otherwise both see an erasure mark. A fresh mask for each use, independent of the code and all messages, lets the shared bit survive with probability `s`. The encoder does not know the masks. The fourth bit `d` is never observed.

## Hold the displacement and track what was lost

Over the binary field, pin the input difference `B−A` using XOR before reading it. With the same mask on the two endpoints, the visible coordinates of the difference are exactly those retained by that mask. For the affine calculation an erased coordinate can be padded by zero, but the receipt still carries the erasure mark. Without that mark a received zero and a missing bit would be treated as the same observation.

If the shared bit survives, the joint reading identifies `a,b,c` exactly. If erased, the compatible projected inputs agree on `a,b` and may differ in `c`. To recover the raw input, retain `d` in both cases and `c` when it was erased.

Projecting out `d` is safe for **capacity**. For every mask sequence and every codeword, both receivers see the same block after projection. Conversely, setting `d=0` re-encodes any projected codeword with the same readings. The same pointwise identities imply the same error probability under the same mask distribution. Choosing that representative is not proof that the original fourth bit was zero.

## Capacity calculation

The private-message capacity region with vanishing error and no feedback is
`R₁ ≤ 1+s`, `R₂ ≤ 1+s`, and `R₁+R₂ ≤ 2+s` for nonnegative rates.

**Achievability.** Use the two private bit streams at rate 1 each. Assign the shared bit stream to receiver 1 on one predetermined fraction of uses and to receiver 2 on the rest. On its assigned uses each receiver has a binary erasure channel of capacity `s`. Time sharing and dropping unused bits achieve the region in the limit. [Binary erasure channel capacity, MIT information theory notes](https://ocw.mit.edu/courses/6-441-information-theory-spring-2016/f417578e714d472cb08d463825e45f03_MIT6_441S16_chapter_16.pdf#page=11).

**Converse.** Fix the erasure pattern in an `n`-use block and let `K` shared bits survive. For this pattern there are at most `2^(n+K)` possible reading blocks at either receiver and `2^(2n+K)` jointly. Each reading block at one receiver can identify at most one of that receiver's messages, and each joint reading block can identify at most one message pair. For uniformly distributed independent messages, success conditioned on the pattern is bounded above by the corresponding count divided by the number of messages or message pairs, capped at 1. For any positive `δ`, the event `K ≤ n(s+δ)` has probability tending to 1. If a rate exceeds the corresponding bound by more than `δ`, its success tends to zero on that event. Joint success must approach one if both receivers' error probabilities approach zero. This gives all three bounds.

## A projection that does not preserve capacity

For `s=1/2` and `s=1/4`, every input has the **same possible output readings**: the shared bit either arrives or is erased. The probabilities differ, so the sum capacities differ: **5/2 versus 9/4 bits per use**. Keeping only what *can* occur does not preserve this capacity. Keeping the two receivers' full readings under the same noise law does.

## Replay and scope

[Standalone Lean source](verification/mathlib/BroadcastErasureProjection.lean), checked with Lean 4.36.0.

```sh
lean --trust=0 verification/mathlib/BroadcastErasureProjection.lean
```

Lean checks arbitrary-block code transfer for every mask, the fixed-mask displacement law, the exact fibers, restoration of the source with witnesses, and the finite probability and rate arithmetic. The capacity argument above uses the classical binary erasure coding theorem and concentration and is not a Lean declaration. This is an exact noisy family, not a universal broadcast-capacity calculator.
