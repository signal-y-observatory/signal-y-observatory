import SignalY.AffineGlueRecovery
import SignalY.NiemeierSpan
namespace SignalY.GlueAB

def decodePivot (k : Int) : Int := k % 3
def decodeCoeff (k q g : Int) : Int := (k-q*g)/3

theorem pivot_contract (c g : Int) (lo : 0 <= g) (hi : g < 3) :
    decodePivot (3*c+g) = g := by
  unfold decodePivot
  omega

theorem coeff_contract (c g : Int) (q : Int) :
    decodeCoeff (3*c+q*g) q g = c := by
  unfold decodeCoeff
  have h : 3*c+q*g-q*g = 3*c := by omega
  rw [h]
  omega

theorem coeff_sound (k q g : Int) (h : (k-q*g)%3=0) :
    3*decodeCoeff k q g+q*g=k := by
  unfold decodeCoeff
  omega

theorem intermediate_i128 (k q g : Int)
    (hk : -(2^63) <= k) (hk' : k < 2^63)
    (hq : 0 <= q) (hq' : q <= 6)
    (hg : 0 <= g) (hg' : g < 3) :
    -(2^127) <= k-q*g /\ k-q*g < 2^127 := by
  have hb : 0 <= q*g := Int.mul_nonneg hq hg
  have ht : q*g <= 12 := by
    have h1 : q*g <= 6*g := Int.mul_le_mul_of_nonneg_right hq' hg
    omega
  constructor <;> omega

theorem quotient_i64 (k q g : Int)
    (hk : -(2^63) <= k) (hk' : k < 2^63)
    (hq : 0 <= q) (hq' : q <= 6)
    (hg : 0 <= g) (hg' : g < 3) :
    -(2^63) <= decodeCoeff k q g /\ decodeCoeff k q g < 2^63 := by
  have hb : 0 <= q*g := Int.mul_nonneg hq hg
  have ht : q*g <= 12 := by
    have h1 : q*g <= 6*g := Int.mul_le_mul_of_nonneg_right hq' hg
    omega
  unfold decodeCoeff
  constructor <;> omega

#print axioms pivot_contract
#print axioms coeff_contract
#print axioms coeff_sound
#print axioms intermediate_i128
#print axioms quotient_i64
end SignalY.GlueAB
