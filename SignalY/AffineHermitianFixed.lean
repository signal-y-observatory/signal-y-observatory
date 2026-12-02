import SignalY.AffineHermitianCarrier
namespace SignalY.AffineHermitianFixed
open SignalY.AffineHermitian SignalY.AffineHermitianCarrier
def Fixed (n : Nat) := {xs : List Gaussian // xs.length = n}
theorem add_length (a b : List Gaussian) (h : a.length = b.length) :
    (vectorAdd a b).length = a.length := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons y ys => simp at h
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp [vectorAdd, ih ys h]
def addFixed {n : Nat} (a b : Fixed n) : Fixed n :=
  ⟨vectorAdd a.val b.val, (add_length _ _ (a.property.trans b.property.symm)).trans a.property⟩
def imagFixed {n : Nat} (a : Fixed n) : Fixed n :=
  ⟨vectorImag a.val, by simp [vectorImag, a.property]⟩
def negVector (a : List Gaussian) : List Gaussian := a.map (fun x => (-x.1,-x.2))
def negFixed {n : Nat} (a : Fixed n) : Fixed n :=
  ⟨negVector a.val, by simp [negVector, a.property]⟩
def moveFixed {n : Nat} (a b c : Fixed n) : Fixed n := addFixed (addFixed a (negFixed b)) c
def innerFixed {n : Nat} (a b : Fixed n) : Gaussian := pairInner a.val b.val
theorem fixed_polarization {n : Nat} (a b : Fixed n) :
    vectorEnergy (addFixed a b).val = vectorEnergy a.val + vectorEnergy b.val + 2*(innerFixed a b).1 :=
  SignalY.AffineHermitianCarrier.real_polarization a.val b.val
theorem fixed_imaginary_polarization {n : Nat} (a b : Fixed n) :
    vectorEnergy (addFixed a (imagFixed b)).val = vectorEnergy a.val + vectorEnergy b.val - 2*(innerFixed a b).2 :=
  SignalY.AffineHermitianCarrier.imaginary_polarization a.val b.val
theorem fixed_complementary {n : Nat} (r u v : Fixed n) (h : addFixed u v = r) (ho : innerFixed u v = (0,0)) :
    vectorEnergy r.val = vectorEnergy u.val + vectorEnergy v.val :=
  complementary_energy r.val u.val v.val (congrArg Subtype.val h) ho
#print axioms add_length
#print axioms fixed_polarization
#print axioms fixed_imaginary_polarization
#print axioms fixed_complementary
end SignalY.AffineHermitianFixed
