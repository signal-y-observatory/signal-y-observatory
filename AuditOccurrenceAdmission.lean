import AuditOccurrenceCarrier
namespace SignalY.Audit.Occurrence

def consumeOne (o : Occurrence) : Carrier → Option Carrier
  | [] => none
  | x::xs => if x=o then some xs else (consumeOne o xs).map (fun ys => x::ys)

theorem consume_one_sound (o : Occurrence) (h r : Carrier)
    (e : consumeOne o h=some r) :
    ∀ x, multiplicity x h = multiplicity x r + (if o=x then 1 else 0) := by
  induction h generalizing r with
  | nil => simp [consumeOne] at e
  | cons y ys ih =>
    by_cases he : y=o
    · subst y
      simp [consumeOne] at e
      subst r
      intro x
      simp only [multiplicity]
      omega
    · simp only [consumeOne,if_neg he] at e
      cases ec : consumeOne o ys with
      | none => simp [ec] at e
      | some z =>
        simp [ec] at e
        subst r
        intro x
        have q := ih z ec x
        simp only [multiplicity]
        omega

theorem consume_one_exists (o : Occurrence) (h : Carrier) :
    o ∈ h → ∃ r, consumeOne o h=some r := by
  induction h with
  | nil => simp
  | cons y ys ih =>
    intro hm
    by_cases he : y=o
    · exact ⟨ys,by simp [consumeOne,he]⟩
    · have hh : o ∈ ys := by
        rcases List.mem_cons.mp hm with e|e
        · exact False.elim (he e.symm)
        · exact e
      obtain ⟨r,hr⟩ := ih hh
      exact ⟨y::r,by simp [consumeOne,he,hr]⟩

def consume : Carrier → Carrier → Option Carrier
  | h, [] => some h
  | h, o::os => (consumeOne o h).bind (fun r => consume r os)

theorem consume_sound (p h r : Carrier) (e : consume h p=some r) :
    ∀ x, multiplicity x h=multiplicity x r+multiplicity x p := by
  induction p generalizing h r with
  | nil =>
    simp [consume] at e
    subst r
    intro x
    simp [multiplicity]
  | cons o os ih =>
    cases ec : consumeOne o h with
    | none => simp [consume,ec] at e
    | some z =>
      have et : consume z os=some r := by simpa [consume,ec] using e
      intro x
      have a := consume_one_sound o h z ec x
      have b := ih z r et x
      simp only [multiplicity]
      omega

theorem consume_complete (p h : Carrier)
    (hp : ∀ x, multiplicity x p≤multiplicity x h) :
    ∃ r, consume h p=some r := by
  induction p generalizing h with
  | nil => exact ⟨h,rfl⟩
  | cons o os ih =>
    have hh := hp o
    simp [multiplicity] at hh
    have ho : o ∈ h := (multiplicity_positive o h).1 (by omega)
    obtain ⟨z,hz⟩ := consume_one_exists o h ho
    have hs : ∀ x, multiplicity x os≤multiplicity x z := by
      intro x
      have a := hp x
      have b := consume_one_sound o h z hz x
      simp only [multiplicity] at a
      omega
    obtain ⟨r,hr⟩ := ih z hs
    exact ⟨r,by simp [consume,hz,hr]⟩

theorem consume_admission (p h : Carrier) :
    (∃ r, consume h p=some r) ↔ ∀ x, multiplicity x p≤multiplicity x h := by
  constructor
  · rintro ⟨r,e⟩ x
    have h := consume_sound p h r e x
    omega
  · exact consume_complete p h

theorem consume_rejection (p h : Carrier) :
    consume h p=none ↔ ¬ (∀ x, multiplicity x p≤multiplicity x h) := by
  constructor
  · intro e hp
    obtain ⟨r,hr⟩ := consume_complete p h hp
    rw [e] at hr
    contradiction
  · intro hn
    cases e : consume h p with
    | none => rfl
    | some r => exact False.elim (hn ((consume_admission p h).1 ⟨r,e⟩))

def replace (h p q : Carrier) : Option Carrier :=
  (consume h p).map (fun r => r++q)

theorem replace_balance (h p q z : Carrier) (e : replace h p q=some z) :
    ∀ x, multiplicity x z+multiplicity x p=multiplicity x h+multiplicity x q := by
  cases ec : consume h p with
  | none => simp [replace,ec] at e
  | some r =>
    simp [replace,ec] at e
    subst z
    intro x
    rw [multiplicity_append]
    have h := consume_sound p h r ec x
    omega

#print axioms consume_admission
#print axioms consume_rejection
#print axioms replace_balance
end SignalY.Audit.Occurrence