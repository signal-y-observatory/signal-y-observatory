import Audit
import SignalY.AffineSignedResidue
namespace SignalY.Audit.DecoderSoundness
open SignalY.AffineSignedResidue

theorem recover_sound (m h x d : Int) (e : recover m h x = some d) :
    0 <= h /\ 2*h < m /\ -h <= d /\ d <= h /\ d % m = x := by
  unfold recover at e
  split at e
  · contradiction
  · rename_i good
    split at e
    · have hd : x = d := Option.some.inj e
      subst d
      refine ⟨by omega, by omega, by omega, by omega, ?_⟩
      exact Int.emod_eq_of_lt (by omega) (by omega)
    · rename_i upper
      split at e
      · have hd : x-m = d := Option.some.inj e
        subst d
        refine ⟨by omega, by omega, by omega, by omega, ?_⟩
        rw [Int.sub_emod]
        simp [Int.emod_eq_of_lt (by omega : 0 <= x) (by omega : x < m)]
      · contradiction

def checkedExact (xs : List TreeToken) : Option MovementTree := do
  let t <- decodeExact xs
  if encodeTree t = xs then some t else none

theorem checked_exact_sound (xs : List TreeToken) (t : MovementTree)
    (e : checkedExact xs = some t) : encodeTree t = xs := by
  unfold checkedExact at e
  cases hd : decodeExact xs with
  | none => simp [hd] at e
  | some u =>
    simp [hd] at e
    exact e.2 ▸ e.1

theorem checked_exact_roundtrip (t : MovementTree) :
    checkedExact (encodeTree t) = some t := by
  simp [checkedExact, tree_roundtrip]

theorem checked_exact_iff (xs : List TreeToken) (t : MovementTree) :
    checkedExact xs = some t <-> encodeTree t = xs := by
  constructor
  · exact checked_exact_sound xs t
  · intro h
    rw [← h]
    exact checked_exact_roundtrip t

theorem checked_exact_reject (xs : List TreeToken)
    (h : forall t, encodeTree t ≠ xs) : checkedExact xs = none := by
  cases e : checkedExact xs with
  | none => rfl
  | some t => exact False.elim (h t (checked_exact_sound xs t e))

def checkedToken (m h : Int) : TreeToken -> Option TreeToken
  | .leaf d => (recover m h d).map TreeToken.leaf
  | .bundle n => some (.bundle n)

theorem checked_token_roundtrip (m h d : Int) (hh : 0 <= h)
    (hm : 2*h < m) (hd : -h <= d /\ d <= h) :
    checkedToken m h (.leaf (d%m)) = some (.leaf d) := by
  simp [checkedToken, recover_roundtrip m h d hh hm hd]

theorem invalid_leaf_rejected (m h x : Int)
    (bad : x < 0 ∨ m <= x ∨ h < 0 ∨ m <= 2*h) :
    checkedToken m h (.leaf x) = none := by
  simp [checkedToken, recover, bad]

#print axioms recover_sound
#print axioms checked_exact_iff
#print axioms checked_exact_reject
#print axioms checked_token_roundtrip
#print axioms invalid_leaf_rejected
end SignalY.Audit.DecoderSoundness