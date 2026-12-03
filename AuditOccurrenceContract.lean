import AuditOccurrenceMixed
namespace SignalY.Audit.Occurrence

def extendSteps (a r : Int) : Nat → List Replacement
  | 0 => []
  | k+1 => ([edge a r],[edge a r,edge (a+r) r]) :: extendSteps (a+r) r k

theorem extend_replay_count (h : Carrier) (a r : Int) (k : Nat)
    (hm : edge a r ∈ h) :
    ∃ z, replay h (extendSteps a r k)=some z ∧
      arityCount 2 z=arityCount 2 h+k := by
  induction k generalizing h a with
  | zero => exact ⟨h,rfl,by simp⟩
  | succ k ih =>
    obtain ⟨w,hw⟩ := consume_one_exists (edge a r) h hm
    let y := w++[edge a r,edge (a+r) r]
    have er : replace h [edge a r] [edge a r,edge (a+r) r]=some y := by
      simp [replace,consume,hw,y]
    have hy : edge (a+r) r ∈ y := by simp [y]
    obtain ⟨z,hz,hc⟩ := ih y (a+r) hy
    have hb := extension_count h y a r er
    exact ⟨z,by simp [extendSteps,replay,er,hz],by omega⟩

theorem consume_one_order (o : Occurrence) (h z : Carrier)
    (e : consumeOne o h=some z) :
    ∃ l r : Carrier, h=l++o::r ∧ z=l++r ∧ o ∉ l := by
  induction h generalizing z with
  | nil => simp [consumeOne] at e
  | cons x xs ih =>
    by_cases hx : x=o
    · subst x
      simp [consumeOne] at e
      subst z
      exact ⟨[],xs,by simp,by simp,by simp⟩
    · cases ec : consumeOne o xs with
      | none => simp [consumeOne,hx,ec] at e
      | some w =>
        simp [consumeOne,hx,ec] at e
        subst z
        obtain ⟨l,r,hl,hr,hn⟩ := ih w ec
        exact ⟨x::l,r,by simp [hl],by simp [hr],by simp [Ne.symm hx,hn]⟩

#print axioms extend_replay_count
#print axioms consume_one_order
end SignalY.Audit.Occurrence