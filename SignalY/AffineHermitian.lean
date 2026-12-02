import SignalY.AffineMetric
namespace SignalY.AffineHermitian
open EuclideanFamilies
abbrev Gaussian := Int × Int
def plus (a b : Gaussian) : Gaussian := (a.1+b.1,a.2+b.2)
def imag (a : Gaussian) : Gaussian := (-a.2,a.1)
def conj (a : Gaussian) : Gaussian := (a.1,-a.2)
def inner (a b : Gaussian) : Gaussian := (a.1*b.1+a.2*b.2,a.1*b.2-a.2*b.1)
def energy (a : Gaussian) : Int := norm [a.1,a.2]
theorem conjugate_symmetry (a b : Gaussian) : inner a b = conj (inner b a) := by
  apply Prod.ext
  · simp [inner, conj, Int.mul_comm]
  · simp only [inner, conj]
    rw [Int.mul_comm b.1 a.2, Int.mul_comm b.2 a.1]
    omega
theorem self_energy (a : Gaussian) : inner a a = (energy a,0) := by
  apply Prod.ext
  · simp [inner, energy, norm]
  · simp [inner, Int.mul_comm]
theorem positive (a : Gaussian) : 0 ≤ energy a := norm_nonnegative _
theorem real_polarization (a b : Gaussian) :
    energy (plus a b) - energy a - energy b = 2*(inner a b).1 := by
  have h := SignalY.AffineMetric.polarization [a.1,a.2] [b.1,b.2]
  simp [add, dot] at h
  change energy (plus a b) = energy a + energy b + 2*(inner a b).1 at h
  omega
theorem imag_energy (b : Gaussian) : energy (imag b) = energy b := by
  simp [energy, imag, norm, Int.neg_mul, Int.mul_neg, Int.add_comm]
theorem imag_real (a b : Gaussian) : (inner a (imag b)).1 = -(inner a b).2 := by
  change a.1 * (-b.2) + a.2 * b.1 = -(a.1*b.2-a.2*b.1)
  rw [Int.mul_neg]
  omega
theorem imaginary_polarization (a b : Gaussian) :
    energy (plus a (imag b)) - energy a - energy b = -2*(inner a b).2 := by
  have h := real_polarization a (imag b)
  rw [imag_energy, imag_real] at h
  omega
#print axioms conjugate_symmetry
#print axioms self_energy
#print axioms real_polarization
#print axioms imaginary_polarization
end SignalY.AffineHermitian
