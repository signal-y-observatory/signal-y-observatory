# Broadcast erasures: same individual readings, different joint readings

Start from the [shared-erasure broadcast example](BROADCAST-ERASURE-PROJECTION.md). The transmitted bits are `a,b,c,d`. Receiver 1 sees its private bit `a`; receiver 2 sees `b`. Each may see the shared bit `c`. Neither sees `d`. Compare these two ways to generate the mask on each use:

- **Matched:** toss one fair coin; both receivers see `c` or both miss it.
- **Independent:** toss a separate fair coin for each receiver.

Toss fresh coins each use, independently of the messages. There is no feedback. The usual broadcast task requires the two receivers to decode separately.

## Two receivers decoding separately

For each fixed input symbol, the distribution of receiver 1's reading is identical in the two cases, and so is receiver 2's. This is not just equality of output histograms for one chosen input distribution. Represent each use by a pair of independent fair coins, using the first coin twice in the matched case. Receiver 1 then gets exactly the same block in both models. For receiver 2, swapping the two coins at every use is a bijection on all equally likely tapes and makes its whole block match. This relabeling is for the proof, not a change to the code or information given to the decoder.

For any code, the individual decoding error probabilities are therefore unchanged, although the event that either receiver errs can have a different probability. That probability lies between the larger individual error and their sum. Thus vanishing joint error is equivalent to both individual errors vanishing, in either model. This is a concrete instance of the classical conditional-marginal principle for memoryless broadcast without feedback.

The previous capacity region carries over: nonnegative rates with `R₁ ≤ 3/2`, `R₂ ≤ 3/2`, and `R₁+R₂ ≤ 5/2`. The **sum capacity stays 5/2 bits per use**. The rearrangement preserves the task, not the full paired reading.

## What changes when a single decoder gets both readings

Now give a single decoder both receiver outputs and ask it to recover both messages. This is a different task.

| Mask model | Probability at least one receiver gets the shared bit | Pooled sum capacity |
| --- | ---: | ---: |
| Matched | 1/2 | 5/2 |
| Independent | 3/4 | 11/4 |

Pooling always recovers both private bits. The pooled reader recovers the shared bit exactly when at least one mask lets it through. Coding over the resulting binary erasure channel achieves the displayed rates; its capacity is the survival probability. Conversely, condition on the full masks, which are independent of the input. For a block of length `n` with at least one shared-bit delivery on `K` uses, there are at most `2^(2n+K)` reading blocks once the masks are fixed. No decoder can correctly identify more messages than that. Concentration of `K/n` at the union survival probability gives the upper bound. The extra mask information cannot increase this rate. [Binary erasure channel reference](https://ocw.mit.edu/courses/6-441-information-theory-spring-2016/f417578e714d472cb08d463825e45f03_MIT6_441S16_chapter_16.pdf#page=11).

The independent model can deliver to receiver 1 but not receiver 2. No matched mask produces that paired reading for the same input. This is exactly the distinction that must remain in the record if the question changes to pooled decoding. It also explains why the pooled bound of `11/4` is not the capacity for separate receivers.

## Replay

[Standalone Lean source](verification/mathlib/BroadcastErasureCoupling.lean), checked with Lean 4.36.0.

`lean --trust=0 verification/mathlib/BroadcastErasureCoupling.lean`

Lean verifies the tape involution, both block-reading identities and their use by any fixed encoder/decoders, all eight finite mask counts, the exact pooled reading, the one-sided delivery that cannot occur under matched masks, and the pointwise inequalities used for the error bounds. The capacity conclusions above combine those identities with probability and coding arguments written in prose.
