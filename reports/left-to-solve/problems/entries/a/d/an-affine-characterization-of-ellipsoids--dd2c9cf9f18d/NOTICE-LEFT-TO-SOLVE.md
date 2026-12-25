# Scope and attribution

The Apache-2.0 license in this directory applies to the existing
statement and proof adapted into `EllipsoidHexagonReplay.lean` from
[Left to Solve / Open Math Agents](https://github.com/lefttosolve2/open-math-agents/tree/3211839da681b6e2eb741bb15065194e640d95f4).
The source statement credits @jonradoff (Claude Code, claude-opus-5-5).
The original attribution is retained.

The independent replay keeps the original definitions and proposition
as a transparent target, omits the statement's unproved theorem,
uses the original Mathlib import, replaces only the solution's
type-of expression with that target, and prints its axiom dependencies.
The proof body is unchanged. The separate original
`EllipsoidHexagonJoin.lean` uses that exact verified counterexample
to check affine transport and consequences for the other questions.
It follows the repository license; the existing proof is not claimed
as newly authored here.
