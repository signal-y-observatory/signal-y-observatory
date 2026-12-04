import AuditOccurrenceIdentityReceipt
namespace SignalY.OccurrenceIdentity

theorem generated_receipt_before (s : HistoryState) (i : Nat) (ys : List Event)
    (r : Receipt) (h : makeReceipt s i ys = some r) :
    receiptBefore r = s := by
  unfold makeReceipt at h
  split at h
  · cases ht : splitEvent i s.live with
    | none => simp [ht] at h
    | some t =>
      obtain ⟨pre,e,post⟩ := t
      simp [ht] at h
      subst r
      obtain ⟨he,hi⟩ := split_sound i s.live pre post e ht
      rw [receipt_recovery]
      cases s
      simp_all
  · contradiction

theorem generated_receipt_after (s : HistoryState) (i : Nat) (ys : List Event)
    (r : Receipt) (h : makeReceipt s i ys = some r) :
    guardedAdvance s i ys = some (receiptAfter r) := by
  unfold makeReceipt at h
  split at h
  · rename_i hg
    have hh : validBool s = true ∧ historyBool s i ys = true := by simpa using hg
    have hv := (validBool_spec s).1 hh.1
    have ha := (historyBool_spec s i ys).1 hh.2
    cases ht : splitEvent i s.live with
    | none => simp [ht] at h
    | some t =>
      obtain ⟨pre,e,post⟩ := t
      simp [ht] at h
      subst r
      obtain ⟨he,hi⟩ := split_sound i s.live pre post e ht
      have hn : (pre.map Event.id ++ [e.id] ++ post.map Event.id).Nodup := by
        have hu := hv.1
        unfold uniqueIds at hu
        rw [he] at hu
        simpa using hu
      have hpre : ∀ f ∈ pre, f.id ≠ e.id := by
        intro f hf hf'
        have hm : e.id ∈ pre.map Event.id := by
          rw [← hf']
          exact List.mem_map.mpr ⟨f,hf,rfl⟩
        have hleft := (List.nodup_append.mp hn).1
        have hd := (List.nodup_append.mp hleft).2.2
        exact hd e.id hm e.id (by simp) rfl
      have hpost : ∀ f ∈ post, f.id ≠ e.id := by
        intro f hf hf'
        have hm : e.id ∈ post.map Event.id := by
          rw [← hf']
          exact List.mem_map.mpr ⟨f,hf,rfl⟩
        have hd := (List.nodup_append.mp hn).2.2
        exact hd e.id (by simp) e.id hm rfl
      have hb : receiptBefore ⟨pre,shape e,post,ys,s.used⟩ = s := by
        rw [receipt_recovery]
        cases s
        simp_all
      rw [guarded_advance_exact s i ys hv ha, ← hi, ← hb]
      exact congrArg some (receipt_forward pre post e ys _ hpre hpost)
  · contradiction

theorem generated_roundtrip (s t : HistoryState) (i : Nat) (ys : List Event)
    (r : Receipt) (hr : makeReceipt s i ys = some r)
    (ht : guardedAdvance s i ys = some t) :
    undo r t = some s := by
  have he := generated_receipt_after s i ys r hr
  rw [ht] at he
  have hd := Option.some.inj he
  rw [hd, undo_exact, generated_receipt_before s i ys r hr]

#print axioms generated_receipt_before
#print axioms generated_receipt_after
#print axioms generated_roundtrip
end SignalY.OccurrenceIdentity