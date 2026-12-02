import SignalY.AffineSignedResidue

namespace SignalY.ExtensionIntervalAudit
open SignalY.AffineSignedResidue
theorem history_recoverable (a b : Int) (t u : MovementTree)
    (h : encodeTree t = encodeTree u) : t = u := by
  have e := congrArg (recoverRecord a (b-a)) h
  rw [record_roundtrip, record_roundtrip] at e
  exact congrArg (fun q : Int × Int × MovementTree => q.2.2) (Option.some.inj e)

theorem same_endpoint_distinct_history (a b : Int) (t u : MovementTree)
    (hne : t ≠ u) :
    recoverRecord a (b-a) (encodeTree t) = some (a,b,t) ∧
    recoverRecord a (b-a) (encodeTree u) = some (a,b,u) ∧
    encodeTree t ≠ encodeTree u :=
  ⟨record_roundtrip a b t, record_roundtrip a b u,
    fun h => hne (history_recoverable a b t u h)⟩
#print axioms history_recoverable
#print axioms same_endpoint_distinct_history
end SignalY.ExtensionIntervalAudit