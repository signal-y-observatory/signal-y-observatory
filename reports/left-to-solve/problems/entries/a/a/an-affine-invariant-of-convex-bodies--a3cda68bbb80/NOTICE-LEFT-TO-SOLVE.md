# Scope and attribution

The Apache-2.0 license in this directory applies to the source adapted
into `PlanarAlmostSymmetryReplay.lean` from the following repositories.

- Left to Solve / Open Math Agents, statement and proof for mo-160754:
  https://github.com/lefttosolve2/open-math-agents/tree/3211839da681b6e2eb741bb15065194e640d95f4
  (statement credits Sudharsan Rajendiran).
- The catalog proof credits Shubham Milind Phal and Gemini, adapted from:
  https://github.com/shubhamphal/mathoverflow-160754/tree/25cf28d9816b1b91acfaf3f327091ca5a58d5563

Both pinned repositories publish the Apache License 2.0; their license
files differ only by an initial blank line. The upstream license text is
preserved here. No upstream NOTICE file was present at that pinned path.
The source's original attribution is retained.

Changes for independent replay: retain the exact statement's definitions
and proposition as a transparent `target : Prop`, omit the statement's
unproved theorem, replace the OMAStatements import with the original
statement's Mathlib import, use `target` as the type of the same solution,
and print its axioms. The catalog proof body and its mathematical lemmas
are unchanged. The new local work is the independent replay and the
separate shell and correspondence proofs, not authorship of the catalog
proof. The separate original local files follow the repository license.
