import AuditOccurrenceIdentityHistory
namespace SignalY.OccurrenceIdentity

def validBool (s : HistoryState) : Bool :=
  decide (uniqueIds s.live) && decide s.used.Nodup &&
    s.live.all (fun e => s.used.contains e.id)

theorem validBool_spec (s : HistoryState) :
    validBool s = true ↔ valid s := by
  simp [validBool, valid, List.all_eq_true, and_assoc]

def historyBool (s : HistoryState) (i : Nat) (ys : List Event) : Bool :=
  admittedBool s.live i ys &&
    ys.all (fun e => !s.used.contains e.id)

theorem historyBool_spec (s : HistoryState) (i : Nat) (ys : List Event) :
    historyBool s i ys = true ↔ historyAdmission s i ys := by
  simp [historyBool, historyAdmission, admittedBool_spec, List.all_eq_true]

def guardedAdvance (s : HistoryState) (i : Nat) (ys : List Event) :
    Option HistoryState :=
  if validBool s && historyBool s i ys then some (advance s i ys) else none

theorem guarded_advance_exact (s : HistoryState) (i : Nat) (ys : List Event)
    (hv : valid s) (ha : historyAdmission s i ys) :
    guardedAdvance s i ys = some (advance s i ys) := by
  simp [guardedAdvance, (validBool_spec s).2 hv, (historyBool_spec s i ys).2 ha]

theorem guarded_advance_sound (s t : HistoryState) (i : Nat) (ys : List Event)
    (h : guardedAdvance s i ys = some t) :
    valid s ∧ historyAdmission s i ys ∧ t = advance s i ys ∧ valid t := by
  unfold guardedAdvance at h
  split at h
  · rename_i hg
    have hh : validBool s = true ∧ historyBool s i ys = true := by simpa using hg
    have hv := (validBool_spec s).1 hh.1
    have ha := (historyBool_spec s i ys).1 hh.2
    have ht := (Option.some.inj h).symm
    exact ⟨hv,ha,ht,ht.symm ▸ advance_valid s i ys hv ha⟩
  · contradiction

theorem guarded_reuse_rejected (s : HistoryState) (i : Nat) (ys : List Event)
    (e : Event) (he : e ∈ ys) (hu : e.id ∈ s.used) :
    guardedAdvance s i ys = none := by
  have hn : historyBool s i ys ≠ true := by
    intro h
    exact ((historyBool_spec s i ys).1 h).2 e he hu
  simp [guardedAdvance, hn]

#print axioms validBool_spec
#print axioms historyBool_spec
#print axioms guarded_advance_exact
#print axioms guarded_advance_sound
#print axioms guarded_reuse_rejected
end SignalY.OccurrenceIdentity