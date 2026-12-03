import AuditOccurrenceArity
namespace SignalY.Audit.Occurrence

abbrev Replacement := Carrier × Carrier

def replay (h : Carrier) : List Replacement → Option Carrier
  | [] => some h
  | (p,q)::ds => (replace h p q).bind (fun z => replay z ds)

def arityMovement (k : Nat) : List Replacement → Int
  | [] => 0
  | (p,q)::ds => (arityCount k q : Int)-(arityCount k p : Int)+arityMovement k ds

def multiplicityMovement (o : Occurrence) : List Replacement → Int
  | [] => 0
  | (p,q)::ds => (multiplicity o q : Int)-(multiplicity o p : Int)+multiplicityMovement o ds

theorem replay_arity (h z : Carrier) (ds : List Replacement)
    (e : replay h ds=some z) (k : Nat) :
    (arityCount k z : Int)=(arityCount k h : Int)+arityMovement k ds := by
  induction ds generalizing h with
  | nil =>
    simp [replay] at e
    subst z
    simp [arityMovement]
  | cons d ds ih =>
    rcases d with ⟨p,q⟩
    cases er : replace h p q with
    | none => simp [replay,er] at e
    | some y =>
      have et : replay y ds=some z := by simpa [replay,er] using e
      have a := replace_arity_signed h p q y er k
      have b := ih y et
      simp only [arityMovement]
      omega

theorem replay_multiplicity (h z : Carrier) (ds : List Replacement)
    (e : replay h ds=some z) (o : Occurrence) :
    (multiplicity o z : Int)=(multiplicity o h : Int)+multiplicityMovement o ds := by
  induction ds generalizing h with
  | nil =>
    simp [replay] at e
    subst z
    simp [multiplicityMovement]
  | cons d ds ih =>
    rcases d with ⟨p,q⟩
    cases er : replace h p q with
    | none => simp [replay,er] at e
    | some y =>
      have et : replay y ds=some z := by simpa [replay,er] using e
      have a := replace_balance h p q y er o
      have b := ih y et
      simp only [multiplicityMovement]
      omega

theorem replay_append (h : Carrier) (a b : List Replacement) :
    replay h (a++b)=(replay h a).bind (fun z => replay z b) := by
  induction a generalizing h with
  | nil => rfl
  | cons d ds ih =>
    rcases d with ⟨p,q⟩
    cases e : replace h p q with
    | none => simp [replay,e]
    | some y => simpa [replay,e] using ih y

theorem replay_prefix (h z : Carrier) (a b : List Replacement)
    (e : replay h (a++b)=some z) :
    ∃ y, replay h a=some y ∧ replay y b=some z := by
  rw [replay_append] at e
  cases ea : replay h a with
  | none => simp [ea] at e
  | some y => exact ⟨y,rfl,by simpa [ea] using e⟩

theorem replay_reject_prefix (h : Carrier) (a b : List Replacement)
    (e : replay h a=none) : replay h (a++b)=none := by
  rw [replay_append,e]
  rfl

-- Equal aggregate changes do not authorize a missing occurrence.
theorem aggregate_not_admission :
    arityMovement 2 [([[0,1]],[]),([],[[0,1]])]=0 ∧
    replay [] [([[0,1]],[]),([],[[0,1]])]=none := by decide

#print axioms replay_arity
#print axioms replay_multiplicity
#print axioms replay_prefix
#print axioms replay_reject_prefix
#print axioms aggregate_not_admission
end SignalY.Audit.Occurrence