import AuditOccurrenceIdentityHistoryGate
namespace SignalY.OccurrenceIdentity

structure Receipt where
  beforeEvents : List Event
  consumed : Nat × Int × Int
  suffix : List Event
  created : List Event
  priorUsed : List Nat
  deriving DecidableEq, Repr

def receiptBefore (r : Receipt) : HistoryState :=
  ⟨r.beforeEvents ++ [recover r.consumed] ++ r.suffix, r.priorUsed⟩

def receiptAfter (r : Receipt) : HistoryState :=
  ⟨r.beforeEvents ++ r.suffix ++ r.created, r.priorUsed ++ r.created.map Event.id⟩

theorem consume_other (xs : List Event) (i : Nat)
    (h : ∀ e ∈ xs, e.id ≠ i) : consume xs i = xs := by
  induction xs with
  | nil => rfl
  | cons e es ih =>
    have he := h e (by simp)
    have hs : ∀ f ∈ es, f.id ≠ i := fun f hf => h f (by simp [hf])
    have ht := ih hs
    unfold consume at ht
    simp [consume,he,ht]

theorem receipt_recovery (pre post : List Event) (e : Event)
    (ys : List Event) (used : List Nat) :
    receiptBefore ⟨pre,shape e,post,ys,used⟩ =
      ⟨pre ++ [e] ++ post,used⟩ := by
  simp [receiptBefore,affine_recovery]

theorem receipt_forward (pre post : List Event) (e : Event)
    (ys : List Event) (used : List Nat)
    (hp : ∀ f ∈ pre, f.id ≠ e.id)
    (hs : ∀ f ∈ post, f.id ≠ e.id) :
    advance (receiptBefore ⟨pre,shape e,post,ys,used⟩) e.id ys =
      receiptAfter ⟨pre,shape e,post,ys,used⟩ := by
  rw [receipt_recovery]
  have hpre := consume_other pre e.id hp
  have hpost := consume_other post e.id hs
  simp only [advance,replace,receiptAfter,consume,List.filter_append,List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ite_false,List.filter_nil]
  unfold consume at hpre hpost
  rw [hpre,hpost]
  simp

def undo (r : Receipt) (s : HistoryState) : Option HistoryState :=
  if s = receiptAfter r then some (receiptBefore r) else none

theorem undo_exact (r : Receipt) :
    undo r (receiptAfter r) = some (receiptBefore r) := by
  simp [undo]

theorem undo_reject (r : Receipt) (s : HistoryState)
    (h : s ≠ receiptAfter r) : undo r s = none := by
  simp [undo,h]

#print axioms consume_other
#print axioms receipt_recovery
#print axioms receipt_forward
#print axioms undo_exact
#print axioms undo_reject
end SignalY.OccurrenceIdentity