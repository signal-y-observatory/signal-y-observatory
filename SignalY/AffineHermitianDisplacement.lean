import SignalY.AffineHermitianFixed
namespace SignalY.AffineHermitianFixed
open SignalY.AffineHermitian SignalY.AffineHermitianCarrier
def subScalar (a b : Gaussian) : Gaussian := (a.1-b.1,a.2-b.2)
def deltaList : List Gaussian → List Gaussian → List Gaussian
| a::as, b::bs => subScalar b a :: deltaList as bs
| _, _ => []
theorem delta_length (a b : List Gaussian) (h : a.length = b.length) :
    (deltaList a b).length = a.length := by
  induction a generalizing b with
  | nil => rfl
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp [deltaList, ih ys h]
def deltaFixed {n : Nat} (a b : Fixed n) : Fixed n :=
  ⟨deltaList a.val b.val, (delta_length _ _ (a.property.trans b.property.symm)).trans a.property⟩
theorem recover_list (a b : List Gaussian) (h : a.length = b.length) :
    vectorAdd a (deltaList a b) = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [vectorAdd, deltaList]
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      have hs : plus x (subScalar y x) = y := by
        apply Prod.ext <;> simp [plus, subScalar] <;> omega
      simp [vectorAdd, deltaList, hs, ih ys h]
theorem recover_endpoint {n : Nat} (a b : Fixed n) : addFixed a (deltaFixed a b) = b := by
  apply Subtype.ext
  exact recover_list a.val b.val (a.property.trans b.property.symm)
theorem move_list_delta (a b c : List Gaussian) (hab : a.length = b.length) (hac : a.length = c.length) :
    deltaList a (vectorAdd (vectorAdd a (negVector b)) c) = deltaList b c := by
  induction a generalizing b c with
  | nil => cases b <;> cases c <;> simp_all [deltaList, vectorAdd, negVector]
  | cons x xs ih =>
    cases b with
    | nil => simp at hab
    | cons y ys =>
      cases c with
      | nil => simp at hac
      | cons z zs =>
        simp only [List.length_cons, Nat.succ.injEq] at hab hac
        have hs : subScalar (plus (plus x (-y.1,-y.2)) z) x = subScalar z y := by
          apply Prod.ext <;> simp [plus, subScalar] <;> omega
        simp only [negVector, List.map_cons, vectorAdd, deltaList, hs, List.cons.injEq, true_and]
        exact ih ys zs hab hac
theorem move_displacement {n : Nat} (a b c : Fixed n) :
    deltaFixed a (moveFixed a b c) = deltaFixed b c := by
  apply Subtype.ext
  exact move_list_delta a.val b.val c.val (a.property.trans b.property.symm) (a.property.trans c.property.symm)
#print axioms recover_endpoint
#print axioms move_displacement
end SignalY.AffineHermitianFixed
