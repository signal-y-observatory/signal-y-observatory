import Lean

namespace BroadcastProjection

/-- A projection may discard inputs if the receiver pair is recoverable from it. -/
theorem code_lifts {X P M Y₁ Y₂ : Type} {n : Nat}
    (project : X → P) (lift : P → X)
    (sectionLaw : ∀ p, project (lift p) = p)
    (read : P → Y₁ × Y₂)
    (enc : M → Fin n → P) (m : M) :
    (fun i => read (project (lift (enc m i)))) =
    (fun i => read (enc m i)) := by
  funext i
  rw [sectionLaw]

/-- For arbitrary blocklength, projection alone preserves both observations
when the channel factors through the projection. -/
theorem code_projects {X P M Y₁ Y₂ : Type} {n : Nat}
    (project : X → P) (original : X → Y₁ × Y₂) (read : P → Y₁ × Y₂)
    (factors : ∀ x, original x = read (project x))
    (enc : M → Fin n → X) (m : M) :
    (fun i => original (enc m i)) =
    (fun i => read (project (enc m i))) := by
  funext i
  exact factors (enc m i)

abbrev Input := Bool × Bool × Bool × Bool
abbrev Pinned := Bool × Bool × Bool
abbrev Reading := (Bool × Bool) × (Bool × Bool)

def project : Input → Pinned
  | (a, b, c, _) => (a, b, c)

def representative : Pinned → Input
  | (a, b, c) => (a, b, c, false)

def read : Pinned → Reading
  | (a, b, c) => ((a, Bool.xor a c), (b, Bool.xor b c))

def recover : Reading → Pinned
  | ((a, ac), (b, _)) => (a, b, Bool.xor a ac)

theorem representative_recovers (p : Pinned) : project (representative p) = p := by
  rcases p with ⟨a, b, c⟩
  rfl

theorem both_readings_recover (p : Pinned) : recover (read p) = p := by
  rcases p with ⟨a, b, c⟩
  cases a <;> cases c <;> rfl

theorem receivers_each_recover_shared_bit (a b c : Bool) :
    Bool.xor a (read (a,b,c)).1.2 = c ∧ Bool.xor b (read (a,b,c)).2.2 = c := by
  cases a <;> cases b <;> cases c <;> decide

theorem raw_collision :
    ((false,false,false,false) : Input) ≠ (false,false,false,true) ∧
    read (project (false,false,false,false)) = read (project (false,false,false,true)) := by
  decide

/- Over F₂, subtraction and addition both use XOR. The two-point
relationship is defined before either endpoint is read. -/
def displacement : Input → Input → Input
  | (a,b,c,d), (u,v,w,z) =>
    (Bool.xor a u, Bool.xor b v, Bool.xor c w, Bool.xor d z)

def readingDifference : Reading → Reading → Reading
  | ((a,b),(c,d)), ((u,v),(w,z)) =>
    ((Bool.xor a u, Bool.xor b v), (Bool.xor c w, Bool.xor d z))

def joint (x : Input) : Reading := read (project x)

def affineRead (origin : Reading) (x : Input) : Reading :=
  readingDifference (joint x) origin

theorem joint_transports_displacement (A B : Input) :
    readingDifference (joint B) (joint A) = joint (displacement B A) := by
  rcases B with ⟨a,b,c,d⟩
  rcases A with ⟨u,v,w,z⟩
  cases a <;> cases b <;> cases c <;> cases u <;> cases v <;> cases w <;> rfl

private theorem xor_cancel_common (a b o : Bool) :
    Bool.xor (Bool.xor a o) (Bool.xor b o) = Bool.xor a b := by
  cases a <;> cases b <;> cases o <;> rfl

theorem affine_origin_cancels (origin : Reading) (A B : Input) :
    readingDifference (affineRead origin B) (affineRead origin A) =
      joint (displacement B A) := by
  have h (p q o : Reading) :
      readingDifference (readingDifference p o) (readingDifference q o) =
        readingDifference p q := by
    rcases p with ⟨⟨a,b⟩,⟨c,d⟩⟩
    rcases q with ⟨⟨e,f⟩,⟨g,h⟩⟩
    rcases o with ⟨⟨i,j⟩,⟨k,l⟩⟩
    simp only [readingDifference, xor_cancel_common]
  rw [affineRead, affineRead, h, joint_transports_displacement]

theorem joint_fiber_exact (A B : Input) :
    joint A = joint B ↔ project A = project B := by
  constructor
  · intro h
    have hr := congrArg recover h
    simpa [joint, both_readings_recover] using hr
  · intro h
    exact congrArg read h

theorem same_joint_reading_iff_only_fourth_can_differ (A B : Input) :
    joint A = joint B ↔ project (displacement B A) = (false,false,false) := by
  rw [joint_fiber_exact]
  rcases A with ⟨a,b,c,d⟩
  rcases B with ⟨u,v,w,z⟩
  cases a <;> cases b <;> cases c <;> cases u <;> cases v <;> cases w <;> cases d <;> cases z <;> decide

def recoverWithWitness (y : Reading) (d : Bool) : Input :=
  let (a,b,c) := recover y
  (a,b,c,d)

theorem fourth_coordinate_witness_recovers (x : Input) :
    recoverWithWitness (joint x) x.2.2.2 = x := by
  rcases x with ⟨a,b,c,d⟩
  change (let (u,v,w) := recover (read (a,b,c)); (u,v,w,d)) = (a,b,c,d)
  rw [both_readings_recover]

theorem concrete_nonzero_move_vanishes :
    displacement (false,false,false,true) (false,false,false,false) =
        (false,false,false,true) ∧
    joint (false,false,false,true) = joint (false,false,false,false) := by decide

def bits := [false, true]
def allPinned : List Pinned :=
  bits.flatMap fun a => bits.flatMap fun b => bits.map fun c => (a,b,c)

theorem output_counts :
    ((allPinned.map read).eraseDups).length = 8 ∧
    ((allPinned.map (Prod.fst ∘ read)).eraseDups).length = 4 ∧
    ((allPinned.map (Prod.snd ∘ read)).eraseDups).length = 4 := by decide

def duplicatedRead : Pinned → Reading
  | (a, _, c) => ((a, Bool.xor a c), (a, Bool.xor a c))

theorem equal_uniform_marginals_can_have_different_joint_counts :
    ((allPinned.map (Prod.fst ∘ duplicatedRead)).eraseDups).length = 4 ∧
    ((allPinned.map (Prod.snd ∘ duplicatedRead)).eraseDups).length = 4 ∧
    ((allPinned.map duplicatedRead).eraseDups).length = 4 ∧
    (∀ y ∈ [(false,false),(false,true),(true,false),(true,true)],
       ((allPinned.map (Prod.fst ∘ read)).count y = 2) ∧
       ((allPinned.map (Prod.snd ∘ read)).count y = 2) ∧
       ((allPinned.map (Prod.fst ∘ duplicatedRead)).count y = 2) ∧
       ((allPinned.map (Prod.snd ∘ duplicatedRead)).count y = 2)) := by decide

/-- For n uses, each receiver has n private positions and the two share
n more. This characterizes which integral bit budgets can be allocated. -/
theorem slot_budget_iff (n k₁ k₂ : Nat) :
    (∃ s₁ s₂ : Nat, s₁ + s₂ ≤ n ∧ k₁ ≤ n + s₁ ∧ k₂ ≤ n + s₂) ↔
    k₁ ≤ 2*n ∧ k₂ ≤ 2*n ∧ k₁ + k₂ ≤ 3*n := by
  constructor
  · rintro ⟨s₁, s₂, h, h₁, h₂⟩
    omega
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨k₁ - n, k₂ - n, ?_, ?_, ?_⟩ <;> omega

#print axioms code_lifts
#print axioms code_projects
#print axioms representative_recovers
#print axioms both_readings_recover
#print axioms receivers_each_recover_shared_bit
#print axioms raw_collision
#print axioms joint_transports_displacement
#print axioms affine_origin_cancels
#print axioms joint_fiber_exact
#print axioms same_joint_reading_iff_only_fourth_can_differ
#print axioms fourth_coordinate_witness_recovers
#print axioms concrete_nonzero_move_vanishes
#print axioms output_counts
#print axioms equal_uniform_marginals_can_have_different_joint_counts
#print axioms slot_budget_iff
end BroadcastProjection
