import SignalY.AffineHermitian
namespace SignalY.AffineHermitianCarrier
open SignalY.AffineHermitian

def pairInner : List Gaussian → List Gaussian → Gaussian
| a::as, b::bs => plus (inner a b) (pairInner as bs)
| _, _ => (0,0)
def vectorEnergy : List Gaussian → Int
| [] => 0
| a::as => energy a + vectorEnergy as
def vectorAdd : List Gaussian → List Gaussian → List Gaussian
| a::as, b::bs => plus a b :: vectorAdd as bs
| [], bs => bs
| as, [] => as
def vectorImag (a : List Gaussian) := a.map imag
theorem self_energy (a : List Gaussian) : pairInner a a = (vectorEnergy a,0) := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp [pairInner, vectorEnergy, AffineHermitian.self_energy, ih, plus]
theorem real_polarization (a b : List Gaussian) :
    vectorEnergy (vectorAdd a b) = vectorEnergy a + vectorEnergy b + 2*(pairInner a b).1 := by
  induction a generalizing b with
  | nil => simp [vectorAdd, vectorEnergy, pairInner]
  | cons x xs ih =>
    cases b with
    | nil => simp [vectorAdd, vectorEnergy, pairInner]
    | cons y ys =>
      have h := AffineHermitian.real_polarization x y
      simp only [plus] at h
      simp only [vectorAdd, vectorEnergy, pairInner, plus, ih]
      omega
theorem imag_energy (a : List Gaussian) : vectorEnergy (vectorImag a) = vectorEnergy a := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    change energy (imag x) + vectorEnergy (vectorImag xs) = energy x + vectorEnergy xs
    rw [AffineHermitian.imag_energy, ih]
theorem imag_real (a b : List Gaussian) : (pairInner a (vectorImag b)).1 = -(pairInner a b).2 := by
  induction a generalizing b with
  | nil => rfl
  | cons x xs ih =>
    cases b with
    | nil => rfl
    | cons y ys =>
      change (inner x (imag y)).1 + (pairInner xs (vectorImag ys)).1 = -((inner x y).2 + (pairInner xs ys).2)
      rw [AffineHermitian.imag_real, ih]
      omega
theorem imaginary_polarization (a b : List Gaussian) :
    vectorEnergy (vectorAdd a (vectorImag b)) = vectorEnergy a + vectorEnergy b - 2*(pairInner a b).2 := by
  rw [real_polarization, imag_energy, imag_real]
  omega
theorem complementary_energy (r u v : List Gaussian) (h : vectorAdd u v = r) (ho : pairInner u v = (0,0)) :
    vectorEnergy r = vectorEnergy u + vectorEnergy v := by
  rw [← h, real_polarization, ho]
  simp
#print axioms self_energy
#print axioms real_polarization
#print axioms imaginary_polarization
#print axioms complementary_energy
end SignalY.AffineHermitianCarrier
