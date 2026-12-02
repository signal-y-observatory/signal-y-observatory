import AuditMachineReplay
namespace SignalY.Audit.MachineBoundary
open SignalY.AffineSignedResidue

def checkedSub (a d : Int) : Option Int :=
  if fits (a-d) then some (a-d) else none

def checkedRewind (a : Int) : List Int → Option Int
  | [] => some a
  | d::ds => do
    let b ← checkedRewind a ds
    checkedSub b d

theorem reverse_exact (ds : List Int) (a : Int)
    (ha : fits a) (hp : prefixFits a ds) :
    checkedRewind (replay a ds) ds = some a := by
  induction ds generalizing a with
  | nil => rfl
  | cons d ds ih =>
    have hs : fits (a+d) ∧ prefixFits (a+d) ds := hp
    have he : a+d-d = a := by omega
    simp [checkedRewind, replay, ih (a+d) hs.1 hs.2, checkedSub, he, ha]

theorem checked_reverse_roundtrip (ds : List Int) (a b : Int)
    (ha : fits a) (e : checkedReplay a ds = some b) :
    checkedRewind b ds = some a := by
  have h := replay_sound ds a b e
  rw [h.2]
  exact reverse_exact ds a ha h.1

theorem pair_reverse_roundtrip (ds : List Int) (a b x y : Int)
    (ha : fits a) (hb : fits b)
    (hx : checkedReplay a ds = some x)
    (hy : checkedReplay b ds = some y) :
    checkedRewind x ds = some a ∧ checkedRewind y ds = some b ∧ y-x = b-a :=
  ⟨checked_reverse_roundtrip ds a x ha hx,
   checked_reverse_roundtrip ds b y hb hy, pair_locked ds a b x y hx hy⟩

#print axioms reverse_exact
#print axioms checked_reverse_roundtrip
#print axioms pair_reverse_roundtrip
end SignalY.Audit.MachineBoundary