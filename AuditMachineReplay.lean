import AuditMachineBoundary
namespace SignalY.Audit.MachineBoundary
open SignalY.AffineSignedResidue

instance (x : Int) : Decidable (fits x) := by unfold fits; infer_instance

def checkedAdd (a d : Int) : Option Int :=
  if fits (a+d) then some (a+d) else none

def checkedReplay (a : Int) : List Int → Option Int
  | [] => some a
  | d::ds => do
    let b ← checkedAdd a d
    checkedReplay b ds

def prefixFits (a : Int) : List Int → Prop
  | [] => True
  | d::ds => fits (a+d) ∧ prefixFits (a+d) ds

theorem replay_exact (ds : List Int) (a : Int) (h : prefixFits a ds) :
    checkedReplay a ds = some (replay a ds) := by
  induction ds generalizing a with
  | nil => rfl
  | cons d ds ih =>
    have hs : fits (a+d) ∧ prefixFits (a+d) ds := h
    simp [checkedReplay, checkedAdd, hs.1, replay, ih _ hs.2]

theorem replay_sound (ds : List Int) (a b : Int)
    (e : checkedReplay a ds = some b) :
    prefixFits a ds ∧ b = replay a ds := by
  induction ds generalizing a b with
  | nil =>
    have he : a = b := Option.some.inj e
    exact ⟨trivial, he.symm⟩
  | cons d ds ih =>
    by_cases hf : fits (a+d)
    · have he : checkedReplay (a+d) ds = some b := by
        simpa [checkedReplay, checkedAdd, hf] using e
      have s := ih _ _ he
      exact ⟨⟨hf,s.1⟩,s.2⟩
    · simp [checkedReplay, checkedAdd, hf] at e

theorem replay_reject (ds : List Int) (a : Int) :
    checkedReplay a ds = none ↔ ¬ prefixFits a ds := by
  constructor
  · intro e h
    rw [replay_exact ds a h] at e
    contradiction
  · intro h
    cases e : checkedReplay a ds with
    | none => rfl
    | some b => exact False.elim (h (replay_sound ds a b e).1)

theorem pair_locked (ds : List Int) (a b x y : Int)
    (hx : checkedReplay a ds = some x)
    (hy : checkedReplay b ds = some y) :
    y-x = b-a := by
  rw [(replay_sound ds a x hx).2, (replay_sound ds b y hy).2]
  exact replay_translation ds a b

#print axioms replay_exact
#print axioms replay_sound
#print axioms replay_reject
#print axioms pair_locked
end SignalY.Audit.MachineBoundary