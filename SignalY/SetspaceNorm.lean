import SignalY.SetspaceSpectral
import SignalY.AffineHermitian
namespace SignalY.SetspaceNorm
open SignalY.AffineHermitian
def mul (a b : Gaussian) : Gaussian :=
  (a.1*b.1-a.2*b.2,a.1*b.2+a.2*b.1)
def sqnorm (a : Gaussian) : Int := a.1*a.1+a.2*a.2
theorem energy_bridge (a : Gaussian) : sqnorm a = energy a := by
  simp [sqnorm, energy, EuclideanFamilies.norm]
theorem norm_mul (a b : Gaussian) :
    sqnorm (mul a b) = sqnorm a * sqnorm b := by
  simp only [sqnorm,mul,Int.sub_mul,Int.mul_sub,Int.add_mul,Int.mul_add]
  simp only [Int.mul_assoc]
  rw [Int.mul_left_comm b.1 a.1 b.1]
  try omega
  all_goals simp only [Int.mul_left_comm, Int.mul_comm, Int.mul_assoc] <;> omega
def pow (a : Gaussian) : Nat → Gaussian
  | 0 => (1,0)
  | n+1 => mul (pow a n) a
theorem norm_pow (a : Gaussian) (n : Nat) :
    sqnorm (pow a n) = sqnorm a ^ n := by
  induction n with
  | zero => simp [pow,sqnorm]
  | succ n ih => rw [pow,norm_mul,ih,Int.pow_succ]
#print axioms energy_bridge
#print axioms norm_mul
#print axioms norm_pow
end SignalY.SetspaceNorm
