import AuditOccurrenceAdmission
namespace SignalY.Audit.Occurrence

theorem consume_one_arity (o : Occurrence) (h r : Carrier)
    (e : consumeOne o h=some r) (k : Nat) :
    arityCount k h=arityCount k r+(if o.length=k then 1 else 0) := by
  induction h generalizing r with
  | nil => simp [consumeOne] at e
  | cons y ys ih =>
    by_cases he : y=o
    · subst y
      simp [consumeOne] at e
      subst r
      simp only [arityCount]
      omega
    · simp only [consumeOne,if_neg he] at e
      cases ec : consumeOne o ys with
      | none => simp [ec] at e
      | some z =>
        simp [ec] at e
        subst r
        have q := ih z ec
        simp only [arityCount]
        omega

theorem consume_arity (p h r : Carrier) (e : consume h p=some r) (k : Nat) :
    arityCount k h=arityCount k r+arityCount k p := by
  induction p generalizing h r with
  | nil =>
    simp [consume] at e
    subst r
    simp [arityCount]
  | cons o os ih =>
    cases ec : consumeOne o h with
    | none => simp [consume,ec] at e
    | some z =>
      have et : consume z os=some r := by simpa [consume,ec] using e
      have a := consume_one_arity o h z ec k
      have b := ih z r et
      simp only [arityCount]
      omega

theorem replace_arity_balance (h p q z : Carrier) (e : replace h p q=some z) (k : Nat) :
    arityCount k z+arityCount k p=arityCount k h+arityCount k q := by
  cases ec : consume h p with
  | none => simp [replace,ec] at e
  | some r =>
    simp [replace,ec] at e
    subst z
    rw [arity_append]
    have h := consume_arity p h r ec k
    omega

theorem replace_arity_admissible (h p q z : Carrier) (e : replace h p q=some z) (k : Nat) :
    arityCount k p≤arityCount k h := by
  cases ec : consume h p with
  | none => simp [replace,ec] at e
  | some r =>
    have h := consume_arity p h r ec k
    omega

theorem replace_arity_exact (h p q z : Carrier) (e : replace h p q=some z) (k : Nat) :
    arityCount k z=arityCount k h-arityCount k p+arityCount k q := by
  have hb := replace_arity_balance h p q z e k
  have ha := replace_arity_admissible h p q z e k
  omega

theorem replace_arity_signed (h p q z : Carrier) (e : replace h p q=some z) (k : Nat) :
    (arityCount k z : Int)=(arityCount k h : Int)+(arityCount k q : Int)-(arityCount k p : Int) := by
  have hb := replace_arity_balance h p q z e k
  omega

#print axioms consume_arity
#print axioms replace_arity_balance
#print axioms replace_arity_admissible
#print axioms replace_arity_exact
#print axioms replace_arity_signed
end SignalY.Audit.Occurrence