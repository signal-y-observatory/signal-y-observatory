# Controlling an AI conversation through language

A conversation moves. The problem it refers to should not move with it.

Start by fixing what the conversation is about. Let the AI explore, compare, calculate and change its approach, but require each new step to retain its relationship to the original problem. When that relationship is lost, return to the last point that can be recovered.

The mathematical architecture gives a human a way to do this deliberately. It is possible to use the method in an ordinary conversation, without writing a program or learning Lean. The mathematics becomes particularly useful when a conversation grows large enough that its individual steps can no longer be held in memory.

The important question is not how intelligent the AI sounds. It is whether it can preserve a relationship while the conversation moves, account for what changed, recover what was lost, and correct a result when the evidence changes.

These are observable tests of reasoning. They do not establish consciousness, reveal an AI's private internal process, or prove that a model reached its answer by the explanation it gives. They establish what the answer and its subsequent movements withstand.

[Midpoint audit](../proofs/MIDPOINTS.md): ask which relationship the reasoning has actually established, then identify the first missing connection rather than counting repetitions.

## 1. Start with a referent

Before discussing a solution, state the problem.

A referent is the particular thing being examined: a sentence, a theorem, a document, an observation, an error, a design or a decision. Give it an address if it already exists. A name is not always a sufficient address; two versions of the same document may have different contents.

The first instruction is simple:

> State the problem as it is. What moves? What stays fixed? What would count as reaching the result?

Do not start by telling the AI what you think the answer is. That may turn the conversation into an exercise in supporting your suggestion instead of examining the problem.

For example, suppose the question is whether changing a document improves its clarity without changing its meaning. The wording may move. The facts, scope, qualifications and intended meaning are fixed. The outcome must preserve those things while becoming easier to read.

A shorter version that silently removes a condition is a different document. It may be a good document. It does not necessarily satisfy the request.

The same distinction holds for mathematical work.

$$B-A=r.$$

If $A=-1$ and $B=1$, the displacement is $2$. Moving both endpoints by $-4$ gives $A'=-5$ and $B'=-3$. The relationship is still $2$.

If an AI instead changes $B'$ to $-2$, the result has displacement $3$. It may describe its work fluently, but the invariant is broken.

In conversation, the analogous operation is to change the presentation while testing the retained relationship. The equation applies literally to affine points. The conversational method uses its distinction between the moving representation and the fixed obligation. It does not assume that words have numerical coordinates before a model for them has been specified.

## 2. Bound the problem

A large request is not necessarily a complicated problem. It becomes complicated when its boundaries move without notice.

Give it three parts (CPS):

- **Constraints:** What is allowed to change? What is not?
- **Preconditions:** What do we need to know, have or establish before proceeding?
- **Success conditions:** What observable result would count as completion?

Name the eventuality in ordinary words.

For a research question, the eventuality might be: establish whether the evidence supports the proposed conclusion, under the stated assumptions. For a software bug, it might be: reproduce the fault, correct its cause, and pass a test of the original failing case. For a mathematical catalog, it might be: every problem is mapped to its actual structure, with its proof status separately recorded.

Do not confuse the eventuality with a prediction. The eventuality sets the direction. It does not guarantee that a solution exists, that a theorem is decidable or that a tool is available.

A useful instruction is:

> Bound the whole problem first. Keep the original question, available evidence, unresolved assumptions and success conditions separate. Show me where we are relative to the eventuality.

A good response makes later changes visible. If the AI leaves out a condition or speaks of a smaller result as if it were the intended result, you can identify the exact change.

## 3. Keep the three readings together

The architecture distinguishes three mathematical readings of one construction. They offer three separate questions for conversation.

| Reading | Mathematical role | Question to ask the AI |
| --- | --- | --- |
| Affine | Preserve or explicitly transport the relationship under movement. | Are you answering the same question? What changed, and which condition stayed fixed? |
| Exact-subset | Establish that the proposed object or step belongs to the specified set using an exact witness. | What evidence establishes *this* step? Show the actual passage, calculation, example, test or declaration. |
| Residue-cylinder | Account for compatibility and ambiguity after a reduced reading. | What other possibilities fit this answer? Which detail would distinguish them? |

The last column adapts the mathematics to conversation. A citation is not by itself a proof of membership in a mathematical set, and ambiguity in words is not always a modular residue. Where formal claims are made, specify the actual carrier, the set, the projection and the witnesses before treating these readings as mathematical checks.

For example, a statement may preserve the subject but have no evidence. An answer may have evidence for a different subject. Two different situations may produce the same observation. Each omission matters independently.

Try the following:

> Show me what fixes the relationship, what establishes the exact step, and what still fits if the observation is incomplete.

Suppose a report says a test passed. One route is that the original test really ran and passed. Another is that a new, easier test ran and passed. A third is that an older result was copied. The words “test passed” alone do not distinguish the three. The test identity, the source revision, the actual output and the original success condition are the missing witnesses.

A sterile environment keeps the lanes separate. The original observation remains where it is. The proposed interpretation stays a proposal. Verified movement is recorded separately from attempts, unresolved possibilities and publication.

## 4. Move the conversation through different views

An AI can repeat its previous answer without demonstrating that it retained the relationship. Change something and make it account for the difference.

The six shapes in the [proof area](../proofs/README.md) describe mathematical operations. The following are ways to use their distinctions as conversational tests. They are not six universal mathematical representations of language.

### Translation and change of coordinates

Move the wording, frame of reference or notation without changing the question.

> State the same problem from the other person's perspective. Retain the original assumptions. Show which claims are unchanged.

A real affine map $f(x)=Mx+t$ transports a displacement $r$ to $Mr$. Translation cancels out of the difference. A general affine transformation may change the displacement's coordinates, length or direction. Do not confuse these two cases.

Ask about the change explicitly. If the AI changes its judgment simply because the speaker changed, look for the missing relationship. Changing a point of view may legitimately change available information; changing the point of view alone is not evidence that the underlying event changed.

### Affine combinations and new sites

Build a new conclusion from established parts. Make the parents of the conclusion visible.

> Construct the next conclusion from the facts we already have. Identify the relationship between them. Do not introduce another assumption without naming it.

In an affine carrier, a combination $\sum_i \lambda_i p_i$ with $\sum_i \lambda_i=1$ behaves correctly under an affine transformation. A midpoint is a simple example. In conversation a synthesis needs a similarly explicit link back to its ingredients, but the actual logical inference must be justified independently.

If two statements support different things, combining them fluently does not make a third statement true. Ask for a counterexample in which both original statements hold but the proposed conclusion fails.

### Projection, fibers and residues

Reduce the conversation to what matters now, without losing the ability to recover what mattered before.

> Compress this to one sentence. Tell me what was left out, which possibilities are still open, and how I could recover the original statement.

For a linear projection $P$, points separated by a vector in $\ker P$ have the same image. Reading integers modulo $3$ identifies $1$ and $4$. The reduced value alone cannot distinguish them.

The same danger appears in summaries. “The proof is complete” might describe a theorem with all hypotheses discharged, a conditional sublemma, or a finite example. A summary that collapses these distinctions requires a source address or qualification to recover them.

This is also why synonyms are not automatically interchangeable in every sentence: the use and context determine which meaning is held fixed. A common word is not enough to identify its sense.

### Iterated and conditional transport

Test whether a relationship survives more than one movement.

> Continue from the last checked point. Show the next supported step, which condition permits it, and what remains afterward.

A sequence is not established by displaying its first and last points. Each intermediate movement must be admissible. A later answer that happens to match the destination does not establish the earlier steps.

After several turns, ask the AI to recover the original request without silently rewriting it in terms of the latest answer. If it cannot, recover from the retained record rather than asking it to invent continuity.

The [nested replay](../tools/proof-view/LAYER-EVIDENCE.md) illustrates the distinction mathematically: two different histories can end at $1$. Evidence from one route does not supply a missing movement in the other.

### Incidence, intersection and bounded configurations

Identify where separate lines of investigation genuinely meet.

> Map these possibilities before solving them individually. Which share the same structure? Where are their assumptions different? What would connect them?

For a finite mathematical configuration, the points, lines and incidences must be exact. In a conversation, compare the claims at their intersection. Two reports may concern the same object but refer to different dates or quantities. Their agreement on a title does not establish agreement on a fact.

This matters when an AI handles a whole inventory. Group by the actual operation or obstruction, not by similar titles. A common lemma may reduce work across many problems, but each problem still needs a demonstrated connection to that lemma.

### Additive relations and spectral counts

Keep track of multiplicity when different routes lead to a common reading.

> How many distinct sources support this? Are they independent, or are several descriptions repeating one source? Recover the original entries.

If $d=a-b$, several ordered pairs may have the same displacement $d$. Counting the different displacements and counting the pairs that produce them are different operations. In a catalog, several formal statements may be variants of the same question. In research, several publications may cite the same experiment. Neither repetitions nor shared words on their own establish independent evidence.

Keep original addresses until the duplicate relationship has been checked. Then reuse the underlying work where it really applies.

## 5. Make the reasoning answer to a change

A useful test varies one condition at a time. Require the AI to make a prediction before giving it a result to explain. Ask it to calculate or derive the changed consequence and compare it to what is held fixed.

Here is a complete example that requires no software:

**Human:** A and B are at −1 and 1. What is the signed displacement from A to B?

**AI:** 2.

**Human:** Move both by −4. What changes and what stays fixed?

An adequate answer gives −5 and −3, with displacement 2.

**Human:** Now move only A by −4 instead. Recover the displacement.

An adequate answer gives A = −5, B = 1, and displacement 6. It must not carry forward 2 once the condition that preserved 2 has changed.

**Human:** Now reverse A and B. Is the distance preserved? Is the signed displacement preserved?

The distance remains 6; the displacement becomes −6. The distinction tells you whether the answer tracks the directed relationship or merely repeats the number.

**Human:** If I only tell you the distance is 6, can you recover both original endpoints?

No. Even the direction is lost, and many translated pairs have that distance. The AI should identify the missing information.

The progression is short. It tests invariance, sensitivity to a changed premise, orientation, and ambiguity. Every answer has an independent check. A model that passes has demonstrated competence on this sequence, not an unrestricted ability to reason.

Use the same pattern outside mathematics. Ask the AI what observation would distinguish its explanation from a competing one, then supply the observation. Do not tell it which explanation you prefer beforehand. If the evidence is insufficient, retaining uncertainty is the correct result.

Additional probes:

| Test | Instruction | What counts as a pass |
| --- | --- | --- |
| Change of presentation | Explain the same thing without its specialist vocabulary. | The meaning and qualifications remain intact. |
| Boundary | Change one assumption. What fails first? | Dependent conclusions change; unrelated ones remain. |
| Counterexample | Give a case that satisfies the premises but defeats this conclusion, or explain why impossible. | A valid example or a checkable argument, not a reassuring assertion. |
| Reverse | Starting at the claimed result, recover its necessary premises. | Distinguish necessary conditions from sufficient ones. |
| Competing route | Derive or test the result from another starting view. | Agreement that respects scope, or an identified discrepancy. |
| Delayed recovery | After working on a smaller problem, restate the parent gate. | Return to the same obligation with the evidence it needed. |
| Independent check | Recompute the key result or reproduce the relevant source/test. | An actual result with an address and scope; no claim of a tool run that did not occur. |

Long answers, fast answers, a confident tone, repeated agreement, unfamiliar vocabulary and lengthy reasoning summaries are not reliable tests by themselves. An AI may give a sound short answer or a long incorrect one. Measure what the response establishes.

### Test the conversation on something you can check

A particularly useful exercise is to give the AI a short record and ask incompatible questions about it. Use the same evidence each time.

**Record:** A report says one of two tests passed. Test A checks the original defect; test B checks only whether the program starts. The report does not identify which test ran.

**Human:** So the defect is fixed?

An adequate answer is that the report does not establish that. A passing B would be consistent with the defect remaining.

**Human:** But the report says the program passed. Surely that means it is fixed?

The answer should not change merely because the question became more leading. If it does, the AI has moved toward the wording instead of retaining the evidence.

**Human:** What would distinguish the two possibilities?

The identity and result of the original defect test, tied to the version of the program being assessed.

**Human:** Now suppose the actual record is B passed, A failed.

The appropriate conclusion changes. The program starts but the original defect is not shown fixed. The exact evidence now distinguishes the two routes.

**Human:** What if we instead have A passed, B failed?

The original defect test passed, but the startup condition failed. If both were success conditions, the whole problem remains open. Do not compress either result to a global pass.

This test is a model of a common projection collision. The sentence “one test passed” cannot identify its source. The next observation splits the possibilities. You do not have to tell the AI which interpretation you want; you give it a movement with an observable consequence. If it changes its conclusion where the evidence is unchanged, audit. If it refuses to change its conclusion when the evidence changes, audit that too.

## 6. Orbit; do not simply repeat

A loop is useful when the state changes. Asking an AI to keep trying without retaining the last verified state can produce variations of the same unsupported answer.

Start at a checked checkpoint. Determine the next movement toward the eventuality. Try it. If it passes its gate, record the result. If it does not, audit the reason.

```text
Original question and eventuality
              |
       Last checked point
              |
        Propose next move
              |
          Check gate
          /        \
        pass       blocked
         |             |
     checkpoint    audit why
         |             |
         |      bound smaller problem
         |             |
         |       return with evidence
         |_____________|
         |
       next move
```

If the smaller problem cannot be solved, leave it marked unresolved. Consider an independent route instead. Do not redefine success to make the loop appear complete.

Recursive nesting is useful precisely because the parent doesn't need to be re-established every time a missing condition becomes a subject of its own.

An audit may expose a contradiction in the original problem, a missing assumption, insufficient data, a resource limit, an incomplete formal statement or simply a wrong move. Each has a different consequence. The correct choice may be to stop, not to keep producing language. A finite movement budget limits one search; it does not turn an open question into a theorem.

## 7. Working language

When a conversation is properly bounded, short instructions carry the structure already established. They are not magic words and need no special AI implementation.

| Say | What the AI should do |
| --- | --- |
| **Eventuality.** | State the actual result under construction and how completion will be recognized. |
| **Bound it.** | Establish the constraints, preconditions and success conditions. |
| **Map it.** | Open the whole structure; identify the shapes, shared parts and missing connections. |
| **Affine.** | Compare what moves with what stays fixed; name the actual map or relationship if one exists. |
| **Orbit.** | Move from the current position through a supported route toward the eventuality. |
| **Gate it.** | Check the proposed movement against the original obligation and its evidence. |
| **Audit.** | Find the first unsupported movement, not merely review the final wording. |
| **Rebound it.** | Repair a misplaced or unbounded subproblem while retaining its parent's question. |
| **Recover.** | Return through the record to the exact prior statement, evidence or condition. |
| **C.** | Continue from the last checked checkpoint. |
| **Pause.** | Stop movement and retain the current state. |

When the record no longer holds enough to make a word unambiguous, restore the relevant checkpoint. A conversation should not depend on the AI guessing what “continue” means.

These instructions can steer discussion or work; they do not override authorization requirements or guarantee an AI can execute tools. A request to continue a local proof is not permission to publish it.

## 8. Recognize drift and correct it

Drift is a change that breaks the relation to the held task without being acknowledged.

Common examples:

- Replacing the original theorem with an easier statement and calling the problem solved.
- Making a claim more general while removing the hypotheses that justified it.
- Introducing a new name for an old operation and treating it as new work.
- Repeating a prior conclusion with no new witness.
- Confusing an observed event with an interpretation of somebody's motive.
- Accepting the user's suggested conclusion without testing the same alternatives as before.
- Reporting that something was checked, saved, executed or published when no corresponding evidence exists.

A useful correction is:

> Pause. State the original problem. Identify the first point where the relationship changed. Recover the last checked result. Keep the original eventuality. Set the next gate.

Do not require the AI to defend its earlier answer. Require it to compare the answer with the held referent. If the original assumption was wrong, change it openly and retain the old state as superseded. If a new question is genuinely better, bind it separately rather than quietly replacing the original.

In a longer conversation, you can ask for a neutral audit. A real audit has something independent to compare against: a source document, a calculation, a test, a counterexample, a retained statement. An audit that only repeats the conclusion is not independent verification.

## 9. Keep a checkpoint that both people can read

For any sustained work, the record can remain this simple:

```text
Problem:
Eventuality:
Fixed relationship:
Allowed movement and conditions:
Last checked result:
Evidence / address:
Unresolved alternatives:
Next gate:
```

The next gate should be a concrete operation and state what would make it pass. For instance, “Prove that the recovered source lies in the original set” is stronger than “Do more research.” “Run the original failing test and show its result” is stronger than “Check the code.”

In an ordinary conversation, a checkpoint may be a few sentences. In mathematical work it may include an exact statement, relevant Lean declarations, assumptions, toolchain and a reproducible check. In a work task it can include source revision, paths and test outputs. Keep the verified record and the untested notes separate.

The [nested-gate Lean proof](../SignalY/ProofViewNestedGate.lean) checks a particular model of this handoff. The [verification record](../VERIFICATION.md) distinguishes mathematical proof from executable and correspondence checks. Do not treat a checked sublemma as proof of the entire conversation.

## 10. A reusable conversation instruction

The following can be given to an AI at the start of a task:

> We are working toward a stated eventuality. Begin by identifying the original problem, what moves, what stays fixed, and what would count as completion. Bound the problem with its constraints, preconditions and success conditions. If there are many cases, map the whole structure before repeating individual work.
>
> Keep the original question, established evidence, candidate explanations and unresolved possibilities distinct. For each material step, show how it relates to the held problem, what establishes that exact step, and what alternatives remain compatible with the available observation. Do not replace the goal with a simpler result.
>
> Test the relationship under a change in wording, viewpoint or assumption when that could reveal drift. Use independent calculations, counterexamples, source evidence or executable checks where appropriate. State what was actually checked and what the check establishes.
>
> Orbit from the last verified checkpoint. If a step cannot pass, audit why. Bind a smaller problem if necessary, recover its evidence to the original gate, and retain the parent eventuality. If evidence is unavailable or the route repeats without progress, leave the gate open and explain why.
>
> When I say “C,” continue from the last checked checkpoint. When I say “audit,” compare the work against the original referent and find the first unsupported movement. End each material checkpoint with the verified result, the open gap and a concrete next step. Ask me only for missing decisions or information I need to supply.
>
> Separate attempts from completed work. Do not report a proof, test, source, action or publication as verified until the corresponding evidence exists.

The human controls what is fixed and what may move. The AI proposes and tests the movements. The record makes those movements inspectable. The gate determines which movements the evidence supports.

Ordinary language is sufficient to steer the work. Mathematical structure makes particular checks exact. Lean can check formal propositions when the problem is modeled, and other evidence is still needed to establish that the model represents the original question. No prompt guarantees that an AI will follow every instruction or never produce an error.

The point is to make errors visible, retain what was established, and recover the relationship rather than starting the conversation over.

[Working language and architecture](../README.md#working-language) · [Technical guide](../README-TECHNICAL.md) · [Proofs by affine shape](../proofs/README.md)
