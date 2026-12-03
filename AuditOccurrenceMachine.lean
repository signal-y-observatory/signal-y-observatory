import AuditOccurrenceProjection
namespace SignalY.Audit.Occurrence

def fits64 (x : Int) : Prop := -(2^63) <= x ∧ x < 2^63

instance (x : Int) : Decidable (fits64 x) := by unfold fits64; infer_instance

theorem difference_machine_bound (a b : Int) (ha : fits64 a) (hb : fits64 b) :
    -(2^64)+1 <= b-a ∧ b-a <= 2^64-1 := by
  unfold fits64 at ha hb
  omega

theorem difference_fits128 (a b : Int) (ha : fits64 a) (hb : fits64 b) :
    -(2^127) <= b-a ∧ b-a < 2^127 := by
  have h := difference_machine_bound a b ha hb
  omega

theorem reconstruct_machine_step (a b : Int) (ha : fits64 a) (hb : fits64 b) :
    a+(b-a)=b ∧ fits64 (a+(b-a)) := by
  have e : a+(b-a)=b := by omega
  exact ⟨e, e.symm ▸ hb⟩

#print axioms difference_machine_bound
#print axioms difference_fits128
#print axioms reconstruct_machine_step

def checkedTail (a : Int) : List Int → Option (List Int)
  | [] => some []
  | r::rs => if fits64 (a+r) then (checkedTail (a+r) rs).map (fun xs => (a+r)::xs) else none

theorem checkedTail_roundtrip (a : Int) (xs : List Int) (h : ∀ x ∈ xs, fits64 x) :
    checkedTail a (differences a xs) = some xs := by
  induction xs generalizing a with
  | nil => rfl
  | cons b bs ih =>
    have hb := h b (by simp)
    have ht : ∀ x ∈ bs, fits64 x := fun x hx => h x (by simp [hx])
    have e : a+(b-a)=b := by omega
    simp [differences, checkedTail, e, hb, ih b ht]

def checkedShape : Shape → Option Occurrence
  | .empty => some []
  | .anchored a ds => if fits64 a then (checkedTail a ds).map (fun xs => a::xs) else none

theorem checkedShape_roundtrip (o : Occurrence) (h : ∀ x ∈ o, fits64 x) :
    checkedShape (encodeShape o) = some o := by
  cases o with
  | nil => rfl
  | cons a xs =>
    have ha := h a (by simp)
    have ht : ∀ x ∈ xs, fits64 x := fun x hx => h x (by simp [hx])
    simp [checkedShape, encodeShape, ha, checkedTail_roundtrip a xs ht]

#print axioms checkedTail_roundtrip
#print axioms checkedShape_roundtrip

theorem checkedTail_sound (a : Int) (ds xs : List Int) (h : checkedTail a ds = some xs) :
    xs = reconstructTail a ds ∧ ∀ x ∈ xs, fits64 x := by
  induction ds generalizing a xs with
  | nil => simp [checkedTail] at h; subst xs; simp [reconstructTail]
  | cons r rs ih =>
    by_cases hb : fits64 (a+r)
    · cases he : checkedTail (a+r) rs with
      | none => simp [checkedTail,hb,he] at h
      | some ys =>
        have ht := ih (a+r) ys he
        simp [checkedTail,hb,he] at h
        subst xs
        simp [reconstructTail,ht.1,hb]
        exact ht.1 ▸ ht.2
    · simp [checkedTail,hb] at h

theorem checkedShape_sound (s : Shape) (o : Occurrence) (h : checkedShape s = some o) :
    o = decodeShape s ∧ ∀ x ∈ o, fits64 x := by
  cases s with
  | empty => simp [checkedShape] at h; subst o; simp [decodeShape]
  | anchored a ds =>
    by_cases ha : fits64 a
    · cases he : checkedTail a ds with
      | none => simp [checkedShape,ha,he] at h
      | some xs =>
        have ht := checkedTail_sound a ds xs he
        simp [checkedShape,ha,he] at h
        subst o
        simp [decodeShape,ht.1,ha]
        exact ht.1 ▸ ht.2
    · simp [checkedShape,ha] at h

#print axioms checkedTail_sound
#print axioms checkedShape_sound

theorem checkedShape_exact (s : Shape) (o : Occurrence) :
    checkedShape s = some o ↔ o = decodeShape s ∧ ∀ x ∈ o, fits64 x := by
  constructor
  · exact checkedShape_sound s o
  · intro h
    have e : encodeShape o = s := by rw [h.1, shape_inverse]
    rw [← e]
    exact checkedShape_roundtrip o h.2

theorem checkedShape_reject (s : Shape) :
    checkedShape s = none ↔ ¬ (∀ x ∈ decodeShape s, fits64 x) := by
  constructor
  · intro hn hv
    have h := (checkedShape_exact s (decodeShape s)).2 ⟨rfl,hv⟩
    rw [hn] at h
    contradiction
  · intro hn
    cases h : checkedShape s with
    | none => rfl
    | some o =>
      have hs := checkedShape_sound s o h
      exact False.elim (hn (hs.1 ▸ hs.2))

#print axioms checkedShape_exact
#print axioms checkedShape_reject

def fits128 (x : Int) : Prop := -(2^127) <= x ∧ x < 2^127

theorem accepted_step_fits128 (a r : Int) (ha : fits64 a) (hb : fits64 (a+r)) :
    fits128 r ∧ fits128 (a+r) := by
  have h := difference_fits128 a (a+r) ha hb
  unfold fits128
  unfold fits64 at hb
  omega

theorem overflow_rejects_coordinate (a r : Int) (h : ¬ fits128 (a+r)) :
    ¬ fits64 (a+r) := by
  unfold fits128 at h
  unfold fits64
  omega

#print axioms accepted_step_fits128
#print axioms overflow_rejects_coordinate

theorem machine_step_gate (a r : Int) (ha : fits64 a) :
    (fits128 r ∧ fits128 (a+r) ∧ fits64 (a+r)) ↔ fits64 (a+r) := by
  constructor
  · exact fun h => h.2.2
  · intro h
    have hs := accepted_step_fits128 a r ha h
    exact ⟨hs.1,hs.2,h⟩

#print axioms machine_step_gate
end SignalY.Audit.Occurrence