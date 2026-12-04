import AuditOccurrenceIdentityRoundtrip
namespace SignalY.OccurrenceIdentity

def Step := Nat × List Event

def replayWithReceipts (s : HistoryState) : List Step → Option (HistoryState × List Receipt)
  | [] => some (s,[])
  | (i,ys) :: steps => do
    let r ← makeReceipt s i ys
    let t ← guardedAdvance s i ys
    let (u,rs) ← replayWithReceipts t steps
    pure (u,r::rs)

def undoReplay (s : HistoryState) : List Receipt → Option HistoryState
  | [] => some s
  | r::rs => do
    let t ← undoReplay s rs
    undo r t

theorem replay_roundtrip (steps : List Step) (s t : HistoryState) (rs : List Receipt)
    (h : replayWithReceipts s steps = some (t,rs)) :
    undoReplay t rs = some s := by
  induction steps generalizing s t rs with
  | nil =>
    simp [replayWithReceipts] at h
    rcases h with ⟨rfl,rfl⟩
    rfl
  | cons step steps ih =>
    obtain ⟨i,ys⟩ := step
    cases hr : makeReceipt s i ys with
    | none => simp [replayWithReceipts,hr] at h
    | some r =>
      cases ht : guardedAdvance s i ys with
      | none => simp [replayWithReceipts,hr,ht] at h
      | some u =>
        cases hz : replayWithReceipts u steps with
        | none => simp [replayWithReceipts,hr,ht,hz] at h
        | some z =>
          obtain ⟨v,qs⟩ := z
          simp [replayWithReceipts,hr,ht,hz] at h
          rcases h with ⟨rfl,rfl⟩
          have hb := ih u v qs hz
          simp [undoReplay,hb,generated_roundtrip s u i ys r hr ht]

theorem replay_valid (steps : List Step) (s t : HistoryState) (rs : List Receipt)
    (hv : valid s) (h : replayWithReceipts s steps = some (t,rs)) :
    valid t := by
  induction steps generalizing s t rs with
  | nil =>
    simp [replayWithReceipts] at h
    rcases h with ⟨rfl,rfl⟩
    exact hv
  | cons step steps ih =>
    obtain ⟨i,ys⟩ := step
    cases hr : makeReceipt s i ys with
    | none => simp [replayWithReceipts,hr] at h
    | some r =>
      cases ht : guardedAdvance s i ys with
      | none => simp [replayWithReceipts,hr,ht] at h
      | some u =>
        cases hz : replayWithReceipts u steps with
        | none => simp [replayWithReceipts,hr,ht,hz] at h
        | some z =>
          obtain ⟨v,qs⟩ := z
          simp [replayWithReceipts,hr,ht,hz] at h
          rcases h with ⟨rfl,rfl⟩
          exact ih u v qs (guarded_advance_sound s u i ys ht).2.2.2 hz

#print axioms replay_roundtrip
#print axioms replay_valid
end SignalY.OccurrenceIdentity