# Public acknowledgments make erasure correlation matter

Start from the [shared-versus-independent example](BROADCAST-ERASURE-COUPLING.md). Every use delivers private bits `a` and `b` to their respective receivers; each receiver sees the shared bit `c` with probability one half. In one channel the two masks always match. In the other they are independent. Masks are fresh each use and independent of the messages. The fourth input bit is invisible and remains irrelevant.

The change is **public causal acknowledgments**: after each use, the two erasure flags are revealed to the sender and both receivers, without consuming a channel use. The receivers do not pool the contents of their readings. The sender cannot see a future flag. Without feedback, both channels have private sum capacity `5/2`. With these acknowledgments the matched channel still has capacity `5/2`, while the independent channel has capacity **`13/5 = 2.6` bits per use**.

## What the feedback preserves

A one-sided acknowledgment identifies an exact new fact: the other receiver has a bit its intended receiver still needs. Keep that bit's address and acknowledgment together. Suppose receiver 2 already has bit `x` intended for receiver 1, and receiver 1 already has bit `y` intended for receiver 2. The sender can transmit `x XOR y`. Whoever receives it recovers the bit they need using the bit they already hold. The other receiver's pending bit is not marked delivered on the same acknowledgment. A missing acknowledgment cannot close its queue step.

Matched erasures never give such a one-sided witness. Independent masks give the two one-sided outcomes on two of the four equally likely flag pairs. Neither single-receiver probability changed.

## Achievability: independent erasures

This uses the two-stage queue-and-XOR strategy known for erasure broadcast channels. [Wang, broadcast packet erasure channels with feedback](https://arxiv.org/abs/1010.2436).

1. Start with `m` shared-stream bits intended for each receiver. Send each until at least one receiver receives it. The probability that at least one receives in a use is `3/4`, so the first stage takes `8m/3 + o(m)` uses in probability. Among the first successful flag pairs, the wrong receiver alone hears one in three, leaving `m/3 + o(m)` bits per receiver in the overheard queues.
2. While both queues have entries, send the XOR of their heads. Remove each head independently on its intended receiver's acknowledgment. Once one queue empties, send the other head directly until that queue empties. Each unfinished receiver removes a bit with probability `1/2` per use, so both finish in `2m/3 + o(m)` additional uses in probability. Everyone can track the addresses from the public flags and the deterministic schedule.

These time bounds follow from the law of large numbers for the geometric waiting times in stage 1 and the Bernoulli successes in stage 2. Use a fixed block deadline just above `10m/3` and count overruns as failures, then take the slack to zero after the large-block limit. The shared stream thus sends `2m` bits in about `10m/3` uses, or `3/5` bits per use. The private streams carry two more bits per use throughout.

## Converse: independent erasures

Make receiver 2 stronger by giving it both receivers' outputs. Let both receivers keep the mask pair in their outputs; these flags are independent of the input on that use. Receiver 1's augmented output is a deterministic projection of the stronger output. For this physically degraded broadcast channel, even full causal output feedback does not enlarge the region. Use its no-feedback converse `R₁ ≤ I(U;Y₁)` and `R₂ ≤ I(X;Y₂*|U)`, for some auxiliary `U` and input `X`. [El Gamal, The Feedback Capacity of Degraded Broadcast Channels](https://isl.stanford.edu/groups/elgamal/abbas_publications/C001.pdf#page=1).

Dropping constant-size flags from the entropy expressions uses their independence, not a claim that the original channel's joint law is irrelevant:

- Weak receiver: `I(U;Y₁) = I(U;a) + (1/2) I(U;c|a)`.
- Strong receiver: `I(X;Y₂*|U) = H(a,b|U) + (3/4) H(c|a,b,U)`.

Multiply the first bound by 2 and the second by `4/3`. The terms for `a,b` total at most `2 + 4/3`: expand `H(a,b|U)` and use that each input is binary. The `c` terms add to at most `H(c|a) ≤ 1`, because conditioning on `b` cannot increase `H(c|a,U)`. Clearing denominators gives `6R₁+4R₂ ≤ 13`. Reverse the stronger and weaker receivers to get `4R₁+6R₂ ≤ 13`. Adding gives `R₁+R₂ ≤ 13/5`, matching the achievable sum.

## Converse: matched erasures

Even a pooled decoder can see at most `2^(2n+K)` distinct output blocks once the full flag tape is fixed, where `K` shared bits survived in `n` uses. This holds with feedback, because every adaptive output is still one of those blocks. The flag tape is independent of the messages, and each block can decode at most one message pair. Since `K/n` tends to `1/2`, no reliable code has sum rate above `5/2`. The existing no-feedback code achieves it.

## Verification scope

[Standalone Lean proof](verification/mathlib/BroadcastErasureFeedback.lean).

Run `lean --trust=0 verification/mathlib/BroadcastErasureFeedback.lean` with Lean 4.36.0. The file checks exact flag counts, XOR recovery with retained witnesses, head advancement on acknowledgments, and the rate arithmetic. The law of large numbers and the degraded-channel converse above are mathematical arguments, not Lean declarations. The result is for this channel and this public feedback model.
