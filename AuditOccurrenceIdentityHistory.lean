import AuditOccurrenceIdentityGate
namespace SignalY.OccurrenceIdentity

structure HistoryState where
  live : List Event
  used : List Nat
  deriving DecidableEq, Repr

def valid (s : HistoryState) : Prop :=
  uniqueIds s.live ∧ s.used.Nodup ∧
  ∀ e ∈ s.live, e.id ∈ s.used

def historyAdmission (s : HistoryState) (i : Nat) (ys : List Event) : Prop :=
  admitted s.live i ys ∧ ∀ e ∈ ys, e.id ∉ s.used

def advance (s : HistoryState) (i : Nat) (ys : List Event) : HistoryState :=
  ⟨replace s.live i ys, s.used ++ ys.map Event.id⟩

theorem historical_retention (s : HistoryState) (i : Nat) (ys : List Event)
    (j : Nat) (hj : j ∈ s.used) : j ∈ (advance s i ys).used := by
  simp [advance,hj]

theorem consumed_id_retained (s : HistoryState) (i : Nat) (ys : List Event)
    (hv : valid s) (ha : historyAdmission s i ys) :
    i ∈ (advance s i ys).used := by
  obtain ⟨e,he,hi⟩ := ha.1.2.1
  have hm := hv.2.2 e he
  rw [hi] at hm
  exact historical_retention s i ys i hm

theorem historical_nonreuse (s : HistoryState) (i : Nat) (ys : List Event)
    (ha : historyAdmission s i ys) (e : Event) (he : e ∈ ys) :
    e.id ∉ s.used := ha.2 e he

theorem advance_valid (s : HistoryState) (i : Nat) (ys : List Event)
    (hv : valid s) (ha : historyAdmission s i ys) : valid (advance s i ys) := by
  refine ⟨replacement_unique s.live ys i ha.1,?_,?_⟩
  · change (s.used ++ ys.map Event.id).Nodup
    rw [List.nodup_append]
    refine ⟨hv.2.1,ha.1.2.2.1,?_⟩
    intro a ha' b hb hab
    obtain ⟨e,he,heq⟩ := List.mem_map.mp hb
    exact ha.2 e he ((heq.trans hab.symm) ▸ ha')
  · intro e he
    change e ∈ consume s.live i ++ ys at he
    change e.id ∈ s.used ++ ys.map Event.id
    rw [List.mem_append] at he ⊢
    rcases he with h | h
    · exact Or.inl (hv.2.2 e ((consume_membership s.live i e).1 h).1)
    · exact Or.inr (List.mem_map.mpr ⟨e,h,rfl⟩)

#print axioms historical_retention
#print axioms consumed_id_retained
#print axioms historical_nonreuse
#print axioms advance_valid
end SignalY.OccurrenceIdentity