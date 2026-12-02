import SignalY.AffineOperator
namespace SignalY.AffineMatrixAdjoint
open SignalY.AffineHermitian
def mul (a b : Gaussian) : Gaussian :=
  (a.1*b.1-a.2*b.2,a.1*b.2+a.2*b.1)
theorem scalar_adjoint (t a b : Gaussian) :
    inner (mul t a) b = inner a (mul (conj t) b) := by
  apply Prod.ext <;> simp [inner,mul,conj] <;> 
    simp only [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub, Int.neg_mul, Int.mul_neg] <;> simp [Int.sub_eq_add_neg, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm, Int.add_assoc, Int.add_left_comm, Int.add_comm] <;> omega
open SignalY.AffineHermitianCarrier
def scale (t : Gaussian) (a : List Gaussian) := a.map (mul t)
theorem vector_adjoint (t : Gaussian) (a b : List Gaussian) :
    pairInner (scale t a) b = pairInner a (scale (conj t) b) := by
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons x xs ih =>
    cases b with
    | nil => rfl
    | cons y ys =>
      change plus (inner (mul t x) y) (pairInner (scale t xs) ys) =
        plus (inner x (mul (conj t) y)) (pairInner xs (scale (conj t) ys))
      rw [scalar_adjoint, ih]
#print axioms scalar_adjoint
#print axioms vector_adjoint

theorem inner_add_left (a b c : Gaussian) :
    inner (plus a b) c = plus (inner a c) (inner b c) := by
  apply Prod.ext <;> simp [inner, plus, Int.add_mul] <;> omega
theorem inner_add_right (a b c : Gaussian) :
    inner a (plus b c) = plus (inner a b) (inner a c) := by
  apply Prod.ext <;> simp [inner, plus, Int.mul_add] <;> omega
theorem inner_vector_add_left (a b c : List Gaussian) (h : a.length = b.length) :
    pairInner (vectorAdd a b) c = plus (pairInner a c) (pairInner b c) := by
  induction a generalizing b c with
  | nil => cases b <;> simp_all [vectorAdd, pairInner, plus]
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      cases c with
      | nil => rfl
      | cons z zs =>
        simp only [List.length_cons, Nat.succ.injEq] at h
        simp only [vectorAdd, pairInner, inner_add_left, ih ys zs h]
        apply Prod.ext <;> simp [plus] <;> omega
theorem inner_vector_add_right (a b c : List Gaussian) (h : b.length = c.length) :
    pairInner a (vectorAdd b c) = plus (pairInner a b) (pairInner a c) := by
  induction b generalizing a c with
  | nil => cases c <;> simp_all [vectorAdd, pairInner, plus]
  | cons y ys ih =>
    cases c with
    | nil => simp at h
    | cons z zs =>
      cases a with
      | nil => rfl
      | cons x xs =>
        simp only [List.length_cons, Nat.succ.injEq] at h
        simp only [vectorAdd, pairInner, inner_add_right, ih xs zs h]
        apply Prod.ext <;> simp [plus] <;> omega
#print axioms inner_vector_add_left
#print axioms inner_vector_add_right

theorem plus_assoc (a b c : Gaussian) : plus (plus a b) c = plus a (plus b c) := by
  apply Prod.ext <;> simp [plus] <;> omega
theorem plus_zero (a : Gaussian) : plus a (0,0) = a := by
  apply Prod.ext <;> simp [plus]
theorem zero_plus (a : Gaussian) : plus (0,0) a = a := by
  apply Prod.ext <;> simp [plus]
theorem scale_length (t : Gaussian) (a : List Gaussian) :
    (scale t a).length = a.length := by simp [scale]
theorem inner_zero_left (b : List Gaussian) :
    pairInner (List.replicate b.length (0,0)) b = (0,0) := by
  induction b with
  | nil => rfl
  | cons x xs ih =>
    simp [List.replicate_succ, pairInner, inner, plus, ih]
def weightedRows (n : Nat) (weights : List Gaussian) (rows : List (List Gaussian)) : List Gaussian :=
  match weights, rows with
  | t :: ts, a :: as => vectorAdd (scale t a) (weightedRows n ts as)
  | _, _ => List.replicate n (0,0)
theorem weighted_length (n : Nat) (weights : List Gaussian) (rows : List (List Gaussian))
    (h : ∀ a ∈ rows, a.length = n) : (weightedRows n weights rows).length = n := by
  induction weights generalizing rows with
  | nil => cases rows <;> simp [weightedRows]
  | cons t ts ih =>
    cases rows with
    | nil => simp [weightedRows]
    | cons a as =>
      have ha : a.length = n := h a (by simp)
      have ht : (weightedRows n ts as).length = n := ih as (by
        intro v hv
        exact h v (by simp [hv]))
      have hs : (scale t a).length = n := (scale_length t a).trans ha
      exact (SignalY.AffineHermitianFixed.add_length _ _ (hs.trans ht.symm)).trans hs
def adjointSum (weights : List Gaussian) (rows : List (List Gaussian)) (b : List Gaussian) : Gaussian :=
  match weights, rows with
  | t :: ts, a :: as => plus (inner t (pairInner a b)) (adjointSum ts as b)
  | _, _ => (0,0)
theorem scalar_inner_one (t q : Gaussian) : inner t q = mul (conj t) q := by
  apply Prod.ext <;> simp [inner, mul, conj, Int.sub_eq_add_neg, Int.neg_mul]

end SignalY.AffineMatrixAdjoint
