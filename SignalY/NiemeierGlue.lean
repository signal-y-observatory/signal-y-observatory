import SignalY.NiemeierEliminationTrace

namespace SignalY.NiemeierGlue

-- Keep the original public theorem name; use the exact-division trace.
theorem gram24_elimination : bareiss 24 1 gram24 = some 1 :=
  gram24_elimination_kernel

#print axioms gram24_elimination

end SignalY.NiemeierGlue
