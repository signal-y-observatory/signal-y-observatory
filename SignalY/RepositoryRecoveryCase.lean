import SignalY.Recovery

namespace SignalY.RepositoryRecoveryCase

open SignalY.Recovery

/-- Specialize the repository's general truncation theorem at a nonzero parent. -/
theorem shared_parent_nonzero :
    truncate 2 1 (decode 3 4) = truncate 2 1 (decode 3 13) := by
  rw [truncate_decode, truncate_decode]
  rfl

theorem distinct_children_nonzero : Ne (decode 3 4) (decode 3 13) := by
  intro equal
  have encoded := congrArg (encode 3) equal
  rw [reconstruct 3 4 (by decide), reconstruct 3 13 (by decide)] at encoded
  omega

end SignalY.RepositoryRecoveryCase
