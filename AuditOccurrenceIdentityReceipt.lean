import AuditOccurrenceIdentityBackward
namespace SignalY.OccurrenceIdentity

def splitEvent (i : Nat) : List Event → Option (List Event × Event × List Event)
  | [] => none
  | e :: es =>
    if e.id = i then some ([],e,es)
    else (splitEvent i es).map (fun (pre,f,post) => (e::pre,f,post))

theorem split_sound (i : Nat) (xs pre post : List Event) (e : Event)
    (h : splitEvent i xs = some (pre,e,post)) :
    xs = pre ++ [e] ++ post ∧ e.id = i := by
  induction xs generalizing pre e post with
  | nil => simp [splitEvent] at h
  | cons f fs ih =>
    by_cases hf : f.id = i
    · simp [splitEvent,hf] at h
      rcases h with ⟨rfl,rfl,rfl⟩
      exact ⟨rfl,hf⟩
    · simp only [splitEvent,if_neg hf] at h
      cases ht : splitEvent i fs with
      | none => simp [ht] at h
      | some t =>
        obtain ⟨p,g,q⟩ := t
        simp [ht] at h
        rcases h with ⟨rfl,rfl,rfl⟩
        obtain ⟨he,hi⟩ := ih p q g ht
        exact ⟨by simp [he],hi⟩

theorem split_exists (i : Nat) (xs : List Event)
    (h : ∃ e ∈ xs, e.id = i) :
    ∃ pre e post, splitEvent i xs = some (pre,e,post) := by
  induction xs with
  | nil => simp at h
  | cons f fs ih =>
    by_cases hf : f.id = i
    · exact ⟨[],f,fs,by simp [splitEvent,hf]⟩
    · have hh : ∃ e ∈ fs, e.id = i := by
        obtain ⟨e,he,hi⟩ := h
        rcases List.mem_cons.mp he with rfl | he
        · exact False.elim (hf hi)
        · exact ⟨e,he,hi⟩
      obtain ⟨pre,e,post,ht⟩ := ih hh
      exact ⟨f::pre,e,post,by simp [splitEvent,hf,ht]⟩

def makeReceipt (s : HistoryState) (i : Nat) (ys : List Event) : Option Receipt :=
  if validBool s && historyBool s i ys then
    (splitEvent i s.live).map (fun (pre,e,post) => ⟨pre,shape e,post,ys,s.used⟩)
  else none

theorem makeReceipt_exists (s : HistoryState) (i : Nat) (ys : List Event)
    (hv : valid s) (ha : historyAdmission s i ys) :
    ∃ r, makeReceipt s i ys = some r := by
  obtain ⟨pre,e,post,h⟩ := split_exists i s.live ha.1.2.1
  exact ⟨⟨pre,shape e,post,ys,s.used⟩,by simp [makeReceipt,(validBool_spec s).2 hv,(historyBool_spec s i ys).2 ha,h]⟩

#print axioms split_sound
#print axioms split_exists
#print axioms makeReceipt_exists
end SignalY.OccurrenceIdentity