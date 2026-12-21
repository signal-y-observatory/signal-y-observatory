# Lean replay

Lean 4.33.1, mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, trust
level zero.

## Local checks

`CoverWitness.lean` passed without warnings. The reported axioms for the
four printed theorems were `propext`, `Classical.choice`, and `Quot.sound`.

ColumnBudget.lean also passed at trust level zero. Its three printed
theorems use only the standard Lean axioms; neither a placeholder nor
native evaluation is used.


GapCount.lean also passed at trust level zero. Its three printed theorems
do not depend on placeholders or native evaluation.

CoverAssembly.lean passed using Lean 4.33.1 alone with trust level zero.
Its two printed theorems use no placeholder or native evaluation.

## Upstream bound

Both original files are pinned at Left to Solve commit
`3211839da681b6e2eb741bb15065194e640d95f4`:

- [Statement](https://github.com/lefttosolve2/open-math-agents/blob/3211839da681b6e2eb741bb15065194e640d95f4/statements/mo-248225.lean):
  SHA-256 `b4190f0529e498cd63f17015a5ab17efa72231cad350f2da34ac0b37c64d00ec`.
- [Proof](https://github.com/lefttosolve2/open-math-agents/blob/3211839da681b6e2eb741bb15065194e640d95f4/proofs/mo-248225.lean):
  SHA-256 `c7f739bc3a776116c19007b37ba0dcc10cb155cfd66c9524326cacf854bed5c3`.

The standalone replay replaced only the statement file's umbrella
`import Mathlib` with the following imports and saved it as
`OMAStatements/S_mo_248225.lean`:

```lean
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact
```

It compiled that module with `lean --trust=0 -o`, added the replay directory
to `LEAN_PATH` under `lake env`, and ran `lean --trust=0` on the original
proof with only `#print axioms OMA.solution` appended. Lean warned about the
intentional placeholder in the *statement* module. The proof exited zero;
`OMA.solution` depended only on `propext`, `Classical.choice`, and
`Quot.sound`, not on the placeholder.
