import AuditOccurrenceContract
namespace SignalY.Audit.Occurrence

def projectOccurrence (o : Occurrence) : Occurrence :=
  o.map (fun a => a % 3)

def projectCarrier (h : Carrier) : Carrier :=
  h.map projectOccurrence

theorem projected_difference (a b : Int) :
    (b%3-a%3)%3=(b-a)%3 := by omega

theorem projected_differences (a : Int) (xs : List Int) :
    (differences (a%3) (projectOccurrence xs)).map (fun d => d%3) =
    (differences a xs).map (fun d => d%3) := by
  induction xs generalizing a with
  | nil => rfl
  | cons b bs ih =>
    change (b%3-a%3)%3 ::
      (differences (b%3) (projectOccurrence bs)).map (fun d => d%3) =
      (b-a)%3 :: (differences b bs).map (fun d => d%3)
    rw [projected_difference,ih]

theorem projected_arity (o : Occurrence) :
    (projectOccurrence o).length=o.length := by simp [projectOccurrence]

theorem projected_arity_count (h : Carrier) (k : Nat) :
    arityCount k (projectCarrier h)=arityCount k h := by
  induction h with
  | nil => rfl
  | cons o os ih =>
    change (if (projectOccurrence o).length=k then 1 else 0) +
      arityCount k (projectCarrier os) =
      (if o.length=k then 1 else 0)+arityCount k os
    rw [projected_arity,ih]

theorem projected_reconstruction (a : Int) (ds : List Int) :
    projectOccurrence (a::reconstructTail a ds) =
      projectOccurrence (decodeShape (.anchored a ds)) := by rfl

theorem projection_loss :
    projectOccurrence [0,1]=projectOccurrence [3,4] ∧
    ([0,1]:Occurrence)≠[3,4] := by decide

#print axioms projected_differences
#print axioms projected_arity_count
#print axioms projection_loss
end SignalY.Audit.Occurrence