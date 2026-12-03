import AuditTernaryFiniteAdmission
namespace SignalY.Audit.Occurrence

abbrev Occurrence := List Int
abbrev Carrier := List Occurrence

def multiplicity (o : Occurrence) : Carrier → Nat
  | [] => 0
  | x :: xs => (if x=o then 1 else 0)+multiplicity o xs

def arityCount (k : Nat) : Carrier → Nat
  | [] => 0
  | x :: xs => (if x.length=k then 1 else 0)+arityCount k xs

theorem multiplicity_append (o : Occurrence) (a b : Carrier) :
    multiplicity o (a++b)=multiplicity o a+multiplicity o b := by
  induction a with
  | nil => simp [multiplicity]
  | cons x xs ih => simp only [List.cons_append,multiplicity,ih]; omega

theorem multiplicity_positive (o : Occurrence) (a : Carrier) :
    0<multiplicity o a ↔ o ∈ a := by
  induction a with
  | nil => simp [multiplicity]
  | cons x xs ih =>
    by_cases h : x=o
    · subst x
      simp [multiplicity] <;> omega
    · have hn : o≠x := Ne.symm h
      simp [multiplicity,h,hn,ih]

theorem arity_append (k : Nat) (a b : Carrier) :
    arityCount k (a++b)=arityCount k a+arityCount k b := by
  induction a with
  | nil => simp [arityCount]
  | cons x xs ih => simp only [List.cons_append,arityCount,ih]; omega

theorem repeated_occurrence (o : Occurrence) (a : Carrier) :
    multiplicity o (o::o::a)=2+multiplicity o a := by
  simp [multiplicity]
  omega

def differences (a : Int) : List Int → List Int
  | [] => []
  | b::bs => (b-a)::differences b bs

def reconstructTail (a : Int) : List Int → List Int
  | [] => []
  | r::rs => (a+r)::reconstructTail (a+r) rs

theorem reconstruct_differences (a : Int) (bs : List Int) :
    reconstructTail a (differences a bs)=bs := by
  induction bs generalizing a with
  | nil => rfl
  | cons b bs ih =>
    simp only [differences,reconstructTail]
    have e : a+(b-a)=b := by omega
    rw [e,ih]

theorem differences_reconstruct (a : Int) (rs : List Int) :
    differences a (reconstructTail a rs)=rs := by
  induction rs generalizing a with
  | nil => rfl
  | cons r rs ih =>
    simp only [differences,reconstructTail]
    have e : a+r-a=r := by omega
    rw [e,ih]

#print axioms multiplicity_append
#print axioms multiplicity_positive
#print axioms arity_append
#print axioms reconstruct_differences
#print axioms differences_reconstruct
end SignalY.Audit.Occurrence