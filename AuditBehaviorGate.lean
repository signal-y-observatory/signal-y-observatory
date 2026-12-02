import SignalY.AffineOperatorRelation
namespace SignalY.AffineOperator
open SignalY.AffineHermitianFixed
open SignalY.AffineHermitian SignalY.AffineHermitianCarrier

theorem delta_add_list (a b : List Gaussian) (h : a.length = b.length) :
    deltaList a (vectorAdd a b) = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [deltaList, vectorAdd]
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      have e : subScalar (plus x y) x = y := by
        apply Prod.ext <;> simp [subScalar, plus] <;> omega
      simp [deltaList, vectorAdd, e, ih ys h]

theorem delta_add_fixed {n : Nat} (a r : Fixed n) :
    deltaFixed a (addFixed a r) = r := by
  apply Subtype.ext
  exact delta_add_list a.val r.val (a.property.trans r.property.symm)

theorem coordinate_gate {n : Nat} {r : Fixed n} (f : Fixed n → Fixed n)
    (p : Locked r) :
    (f p.val.1, f p.val.2) = (lift f p).val ↔
      f p.val.2 = addFixed (f p.val.1) r := by
  constructor
  · intro h
    exact congrArg Prod.snd h
  · intro h
    exact Prod.ext rfl h

theorem affine_coordinate_gate {n : Nat} (M f : Fixed n → Fixed n)
    (hM : ∀ a b, deltaFixed (f a) (f b) = M (deltaFixed a b))
    (r : Fixed n) (p : Locked r) :
    (f p.val.1, f p.val.2) = (lift f p).val ↔ M r = r := by
  have hr : deltaFixed p.val.1 p.val.2 = r := by
    rw [p.property, delta_add_fixed]
  rw [coordinate_gate]
  have e := hM p.val.1 p.val.2
  rw [hr] at e
  constructor
  · intro h
    rw [h, delta_add_fixed] at e
    exact e.symm
  · intro h
    rw [h] at e
    exact (recover_endpoint (f p.val.1) (f p.val.2)).symm.trans (congrArg (addFixed (f p.val.1)) e)

#print axioms delta_add_fixed
#print axioms coordinate_gate
#print axioms affine_coordinate_gate
end SignalY.AffineOperator