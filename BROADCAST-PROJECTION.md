# Broadcast capacity through an affine projection

## How this differs from the general theorem

The [general broadcast-channel theorem](https://github.com/anadim/information-theory/blob/afdd40a1ec3bff310383716546e023a02926839b/multi-user-channels/broadcast-channel/lean4/K2/MainTheorem.lean#L548-L552) rules out a single algorithm for approximating the private sum capacity of **all** finite rational two-receiver broadcast channels, even at a fixed positive error tolerance. Its [reduction](https://github.com/anadim/information-theory/blob/afdd40a1ec3bff310383716546e023a02926839b/multi-user-channels/broadcast-channel/lean4/K2/MainTheorem.lean#L365-L456) carries a capacity gap that would let such a calculator certify that a program never halts.

This example carries something else: **both receivers' readings, unchanged in both directions across an affine projection**. That preserves capacity of this particular deterministic channel. A code achieves 3 bits per use and a counting bound rules out more. The projection is not a general capacity calculator.

## Hold the question fixed

Find the private-message capacity region of a memoryless two-receiver channel with no feedback. The code can span arbitrarily many uses and its error probability must go to zero. Rates are bits per channel use.

One use takes four binary inputs `(a,b,c,d)`. Receiver 1 observes `(a,a XOR c)`; receiver 2 observes `(b,b XOR c)`. Neither sees `d`. Each decoder can undo its own XOR and obtain `(a,c)` or `(b,c)`. The two readings together recover `(a,b,c)`, not the original value of `d`.

<a name="pin-the-difference-before-projecting"></a>

## Displacement under projection

Take two inputs `A` and `B` and hold their directed difference `r = B − A` fixed. Over the binary field, coordinate subtraction is XOR. The joint reading is a linear map `J`. If the readings are written relative to a different origin `t`, the observed difference is still `(J(B)+t) − (J(A)+t) = J(r)`. Lean checks the displacement law and cancellation of any common output offset.

The joint kernel is exactly the fourth-coordinate direction. For example, `A=0000` and `B=0001` have a nonzero difference but identical receiver readings. The full compatible set for a valid reading is the pair of inputs differing in that fourth bit. Keep the two sources distinct. If actual source recovery is required, one retained fourth bit identifies the exact input; setting it to zero during code design just chooses a representative. Lean checks this separation for all inputs, not only the two examples.

## Why projection preserves the answer

Project `(a,b,c,d)` to `(a,b,c)`. Every original code can be projected symbol by symbol with exactly the same readings at both receivers. Conversely, every projected code lifts by choosing `d=0`. That choice is a representative, not a recovery of the discarded bit. Since the received blocks are identical in each direction for every message pair, the decoders and error rates are unchanged. Lean verifies this transfer for arbitrary blocklength whenever the observation factors through a projection with a representative for every kept state.

## Exact rates

For this channel, the exact capacity region is

```text
R₁ ≥ 0, R₂ ≥ 0
R₁ ≤ 2, R₂ ≤ 2, R₁ + R₂ ≤ 3
```

The maximum private sum rate is **3 bits per use**.

**Achievability.** Use `a` and `b` as one private bit each. Assign the shared bit `c` to one receiver per use by a schedule both decoders know. In `n` uses there are `n` private slots each and `n` shared slots. For integer message lengths `k₁,k₂`, Lean verifies that a feasible allocation of the shared slots exists exactly when `k₁ ≤ 2n`, `k₂ ≤ 2n` and `k₁+k₂ ≤ 3n`. Taking floors and letting `n` grow gives every rate in the stated region, with zero error.

**Converse.** There are four readings per receiver and eight joint readings per use. In `n` uses, at most `4^n` distinct messages for receiver i can ever be output by that receiver's decoder. If the probability it is correct is at least `1−ε` with uniform messages, then `(1−ε) Mᵢ ≤ 4^n`, where `Mᵢ` is the number of its messages. At most one message pair can be decoded correctly from each joint reading block. If joint success is at least `1−ε`, then `(1−ε) M₁ M₂ ≤ 8^n`. Take base-two logs, divide by `n), and let `ε → 0`. If the two error probabilities are defined separately, their sum bounds the joint error. This is a direct counting argument for the standard deterministic-coding definition.

## A projection that loses too much

Compare a channel that gives **both** receivers `(a,a XOR c)`. Under uniformly selected `(a,b,c)`, the single-receiver output histograms of the two channels are identical: four equally common readings each. The duplicate channel has only **four** joint readings, not eight. Its private sum capacity is **2**, achieved by assigning the two available bits to one receiver or time-sharing. Thus matching the *unconditional* output histograms does not guarantee matching capacity. This does not conflict with the statement that the two input-conditioned marginal channels suffice for the standard no-feedback private-message region: those conditional channels are not the same in this comparison.

## Proof scope

[The standalone Lean proof](verification/mathlib/BroadcastProjection.lean) checks affine displacement transport, cancellation of the output origin, the exact joint kernel, recovery with a retained source bit, both directions of code transfer, the output counts and histogram comparison, and the finite slot budget. The passage to asymptotic rates and the converse counting argument are written above; they are not additional Lean declarations. Replay with `lean --trust=0 verification/mathlib/BroadcastProjection.lean` on Lean 4.36.0.

For the classical general deterministic broadcast region, see [Marton (1979), Theorem 3, credited to Pinsker and Marton](https://www.seas.ucla.edu/csl/files/temp/DBCAchievability.pdf#page=3). The exact projection used here does not supply a capacity algorithm for arbitrary noisy channels.
