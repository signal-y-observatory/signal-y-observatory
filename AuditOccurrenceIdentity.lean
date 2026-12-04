import AuditOccurrenceContract
namespace SignalY.OccurrenceIdentity

structure Event where
  id : Nat
  a : Int
  b : Int
  deriving DecidableEq, Repr

def displacement (e : Event) : Int := e.b - e.a

def shape (e : Event) : Nat × Int × Int :=
  (e.id, e.a, displacement e)

def recover (s : Nat × Int × Int) : Event :=
  ⟨s.1, s.2.1, s.2.1 + s.2.2⟩

theorem affine_recovery (e : Event) : recover (shape e) = e := by
  cases e
  simp [recover,shape,displacement]
  omega

def project (e : Event) : Event :=
  ⟨e.id, e.a % 3, e.b % 3⟩

theorem projection_identity (e : Event) : (project e).id = e.id := rfl

theorem duplicate_distinction (e f : Event) (h : e.id ≠ f.id) :
    project e ≠ project f := by
  intro he
  have hh : (project e).id = (project f).id := congrArg Event.id he
  exact h (by simpa only [projection_identity] using hh)

def consume (xs : List Event) (i : Nat) : List Event :=
  xs.filter (fun e => e.id != i)

theorem consume_membership (xs : List Event) (i : Nat) (e : Event) :
    e ∈ consume xs i ↔ e ∈ xs ∧ e.id ≠ i := by
  simp [consume]

theorem consume_distinct (xs : List Event) (e f : Event)
    (hf : f ∈ xs) (h : f.id ≠ e.id) :
    f ∈ consume xs e.id :=
  (consume_membership xs e.id f).2 ⟨hf,h⟩

theorem consume_projection (xs : List Event) (i : Nat) :
    (consume xs i).map project = consume (xs.map project) i := by
  induction xs with
  | nil => rfl
  | cons e es ih =>
    by_cases h : e.id = i <;> simp [consume,project,h] at ih ⊢ <;> simp [ih]

def replace (xs : List Event) (i : Nat) (ys : List Event) : List Event :=
  consume xs i ++ ys

theorem replacement_projection (xs ys : List Event) (i : Nat) :
    (replace xs i ys).map project =
      replace (xs.map project) i (ys.map project) := by
  simp [replace,consume_projection]

#print axioms affine_recovery
#print axioms projection_identity
#print axioms duplicate_distinction
#print axioms consume_membership
#print axioms consume_distinct
#print axioms consume_projection
#print axioms replacement_projection
end SignalY.OccurrenceIdentity