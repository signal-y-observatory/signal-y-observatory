import AuditUniqueAdmission
namespace SignalY.Audit.MachineBoundary
open SignalY.AffineSignedResidue
def fits (x : Int) : Prop := -(2^63) <= x ∧ x < 2^63

theorem recovery_fits (m h x d : Int)
    (hm : fits m) (e : recover m h x = some d) : fits d := by
  have s := SignalY.Audit.DecoderSoundness.recover_sound m h x d e
  unfold fits at *
  omega

theorem residue_fits (m a : Int) (hm : fits m) (hp : 0 < m) :
    fits (a % m) := by
  have lo := Int.emod_nonneg a (by omega : m ≠ 0)
  have hi := Int.emod_lt_of_pos a hp
  unfold fits at *
  omega

theorem difference_fits (m x y : Int) (hm : fits m)
    (hx : 0 <= x ∧ x < m) (hy : 0 <= y ∧ y < m) :
    fits (x-y) := by
  unfold fits at *
  omega

theorem initial_pair_fits (m h a r : Int) (hm : fits m) (hb : 2*h < m)
    (ha : -h <= a ∧ a <= h) (hr : -h <= r ∧ r <= h) :
    fits (a+r) := by
  unfold fits at *
  omega

#print axioms recovery_fits
#print axioms residue_fits
#print axioms difference_fits
#print axioms initial_pair_fits
end SignalY.Audit.MachineBoundary