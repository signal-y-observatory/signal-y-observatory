import SignalY.AllDepthCenter

/-! First abstract carrier checkpoint for physical p. 388 (§7.336.5).
The carrier is defined independently of matrices as the quotient of integer
vectors by the cyclic relations in each slot. This file constructs the action, reconstructs arbitrary additive functions
from their generator images, and proves both round trips up to row congruence.
It identifies the invisible subclass and transports the abstract commutator
layers at every depth. -/
set_option warningAsError true
namespace SignalY.CyclicSumBridge
open SignalY.SecondCenterMatrixReturns SignalY.SecondCenterGroupDiscrepancy
  SignalY.SecondCenterCoefficients

abbrev Vector (n : Nat) := Fin n → Int

def VectorRel {n : Nat} (p : Int) (a : Fin n → Nat) (x y : Vector n) : Prop :=
  ∀ i, p ^ a i ∣ x i - y i

def vectorSetoid {n : Nat} (p : Int) (a : Fin n → Nat) : Setoid (Vector n) where
  r := VectorRel p a
  iseqv := {
    refl := by intro x i; change p ^ a i ∣ x i - x i; simp
    symm := by
      intro x y h i
      change p ^ a i ∣ y i - x i
      rw [show y i-x i = -(x i-y i) by omega, Int.dvd_neg]
      exact h i
    trans := by
      intro x y z h k i
      change p ^ a i ∣ x i-z i
      rw [show x i-z i = (x i-y i)+(y i-z i) by omega]
      exact Int.dvd_add (h i) (k i)
  }

def Carrier {n : Nat} (p : Int) (a : Fin n → Nat) := Quotient (vectorSetoid p a)

def point {n : Nat} {p : Int} {a : Fin n → Nat} (x : Vector n) : Carrier p a :=
  Quotient.mk _ x

theorem point_eq_iff {n : Nat} {p : Int} {a : Fin n → Nat} {x y : Vector n} :
    point (p := p) (a := a) x = point y ↔ VectorRel p a x y :=
  ⟨fun h => Quotient.exact (s := vectorSetoid p a) h,
   fun h => Quotient.sound (s := vectorSetoid p a) h⟩

def zero {n : Nat} {p : Int} {a : Fin n → Nat} : Carrier p a :=
  point (fun _ => 0)

def scale {n : Nat} {p : Int} {a : Fin n → Nat} (c : Int) :
    Carrier p a → Carrier p a :=
  Quotient.lift (fun x => point (fun i => c*x i)) (by
    intro x y h
    apply point_eq_iff.mpr
    intro i
    change p ^ a i ∣ c*x i-c*y i
    rw [← Int.mul_sub, Int.mul_comm]
    exact Int.dvd_mul_of_dvd_left (h i))

def add {n : Nat} {p : Int} {a : Fin n → Nat} :
    Carrier p a → Carrier p a → Carrier p a :=
  Quotient.lift₂ (fun x y => point (fun i => x i+y i)) (by
    intro x y x' y' hx hy
    apply point_eq_iff.mpr
    intro i
    change p ^ a i ∣ (x i+y i)-(x' i+y' i)
    rw [show (x i+y i)-(x' i+y' i) = (x i-x' i)+(y i-y' i) by omega]
    exact Int.dvd_add (hx i) (hy i))

def column {n : Nat} (x : Vector n) : Matrix n := fun i _ => x i

def evalVector {n : Nat} (A : Matrix n) (x : Vector n) : Vector n :=
  fun i => product A (column x) i i

theorem eval_column {n : Nat} (A : Matrix n) (x : Vector n) (i j : Fin n) :
    product A (column x) i j = evalVector A x i := rfl

private theorem column_rel {n : Nat} {p : Int} {a : Fin n → Nat} {x y : Vector n}
    (h : VectorRel p a x y) : RowCongruent p a (column x) (column y) :=
  fun i _ => h i

private theorem evalVector_respects {n : Nat} {p : Int} {a : Fin n → Nat}
    {A : Matrix n} (hA : ModCompatible p a A) {x y : Vector n}
    (h : VectorRel p a x y) : VectorRel p a (evalVector A x) (evalVector A y) :=
  fun i => row_mul_right (column_rel h) hA i i

def action {n : Nat} {p : Int} {a : Fin n → Nat}
    (A : Matrix n) (hA : ModCompatible p a A) : Carrier p a → Carrier p a :=
  Quotient.lift (fun x => point (evalVector A x)) (by
    intro x y h
    exact point_eq_iff.mpr (evalVector_respects hA h))

theorem action_point {n : Nat} {p : Int} {a : Fin n → Nat}
    (A : Matrix n) (hA : ModCompatible p a A) (x : Vector n) :
    action A hA (point x) = point (evalVector A x) := rfl

private theorem eval_basis_scaled {n : Nat} (A : Matrix n) (i j : Fin n) (c : Int) :
    evalVector A (fun k => if k = j then c else 0) i = A i j*c := by
  have same : evalVector A (fun k => if k = j then c else 0) i =
      product A (elementary j i c) i i := by
    simp [evalVector, product, column, elementary]
  rw [same, product_right_elementary]
  simp

theorem action_on_generator {n : Nat} {p : Int} {a : Fin n → Nat}
    {A : Matrix n} (hA : ModCompatible p a A) (j : Fin n) (c : Int) :
    action A hA (point (fun k => if k = j then c else 0)) =
      point (fun i => A i j*c) := by
  rw [action_point]
  exact congrArg point (funext (fun i => eval_basis_scaled A i j c))

theorem action_eq_iff_row {n : Nat} {p : Int} {a : Fin n → Nat}
    {A B : Matrix n} (hA : ModCompatible p a A) (hB : ModCompatible p a B) :
    action A hA = action B hB ↔ RowCongruent p a A B := by
  constructor
  · intro equal i j
    have eq := congrFun equal (point (fun k => if k = j then (1:Int) else 0))
    rw [action_on_generator, action_on_generator] at eq
    simpa using (point_eq_iff.mp eq) i
  · intro h
    funext q
    induction q using Quotient.inductionOn with
    | _ x =>
      apply point_eq_iff.mpr
      exact fun i => row_mul_left h (column x) i i

theorem action_compose {n : Nat} {p : Int} {a : Fin n → Nat}
    {A B : Matrix n} (hA : ModCompatible p a A) (hB : ModCompatible p a B) :
    action (product A B) (mod_compatible_product hA hB) =
      action A hA ∘ action B hB := by
  funext q
  induction q using Quotient.inductionOn with
  | _ x =>
    apply congrArg point
    funext i
    change product (product A B) (column x) i i =
      product A (column (evalVector B x)) i i
    rw [product_assoc]
    rfl

theorem compatible_identity {n : Nat} (p : Int) (a : Fin n → Nat) :
    ModCompatible p a (identity n) := by
  intro i j
  by_cases h : i = j
  · subst j; simp [identity,scalarMatrix]
  · simp [identity,scalarMatrix,h]

theorem action_identity {n : Nat} (p : Int) (a : Fin n → Nat) :
    action (identity n) (compatible_identity p a) = id := by
  funext q
  induction q using Quotient.inductionOn with
  | _ x =>
    apply congrArg point
    funext i
    change product (identity n) (column x) i i = x i
    rw [one_mul]
    rfl

theorem action_additive {n : Nat} {p : Int} {a : Fin n → Nat}
    {A : Matrix n} (hA : ModCompatible p a A) (x y : Carrier p a) :
    action A hA (add x y) = add (action A hA x) (action A hA y) := by
  induction x using Quotient.inductionOn with
  | _ u =>
    induction y using Quotient.inductionOn with
    | _ v =>
      apply congrArg point
      funext i
      change product A (matAdd (column u) (column v)) i i =
        product A (column u) i i + product A (column v) i i
      rw [product_add_right]
      rfl

private theorem dvd_sum {l : List Int} {d : Int}
    (h : ∀ x ∈ l, d ∣ x) : d ∣ l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.sum_cons]
    exact Int.dvd_add (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

theorem p_kernel_iff_allowed {n : Nat} {p : Int} {a : Fin n → Nat} (hp : p ≠ 0)
    (positive : ∀ j, 0 < a j) {A : Matrix n} (hA : ModCompatible p a A) :
    (∀ q, scale p q = zero → action A hA q = zero) ↔ Allowed (InvisibleCoefficient p a) A := by
  constructor
  · intro kills i j
    let c := p^(a j-1)
    have pc : p*c = p^a j := by
      have h : a j = (a j-1)+1 := by have := positive j; omega
      calc
        p*c = p^((a j-1)+1) := by simp [c, Int.pow_succ, Int.mul_comm]
        _ = p^a j := congrArg (fun t : Nat => p^t) h.symm
    have hc : scale p (point (fun k => if k = j then c else 0)) = (zero : Carrier p a) := by
      apply point_eq_iff.mpr
      intro k
      change p^a k ∣ p*(if k=j then c else 0)-0
      by_cases hk : k = j
      · subst k; simp [pc]
      · simp [hk]
    have hz := kills _ hc
    rw [action_on_generator] at hz
    have hd : p^a i ∣ A i j * p^(a j-1) := by
      have hh := (point_eq_iff.mp hz) i
      change p^a i ∣ A i j*c - 0 at hh
      simpa [c] using hh
    exact (invisible_coefficient_threshold p (A i j) hp (a i) (a j) (positive j)).mp hd
  · intro allowed q
    induction q using Quotient.inductionOn with
    | _ x =>
      intro killed
      apply point_eq_iff.mpr
      intro i
      change p^a i ∣ ((List.finRange n).map (fun j => A i j*x j)).sum-0
      rw [Int.sub_zero]
      apply dvd_sum
      intro t ht
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp ht
      have hj := (point_eq_iff.mp killed) j
      change p^a j ∣ p*x j-0 at hj
      have hj' : p^a j ∣ x j*p^1 := by
        rw [Int.pow_one, Int.mul_comm (x j) p]
        simpa using hj
      obtain ⟨k,hk⟩ := (power_factor_threshold p (x j) hp (a j) 1).mp hj'
      have hcan := (invisible_coefficient_threshold p (A i j) hp _ _ (positive j)).mpr (allowed i j)
      rw [hk, ← Int.mul_assoc]
      exact Int.dvd_mul_of_dvd_left hcan


/-- The finite inverse from the manuscript is an actual inverse on the
independently presented cyclic carrier, not merely a matrix equation. -/
theorem onePlus_inverse_on_carrier {n : Nat} (p : Int) (a : Fin n → Nat)
    (X : Matrix n) (h : Allowed (InvisibleCoefficient p a) X)
    (d : Nat) (bound : ∀ j, a j ≤ d+1) :
    let f := action (onePlus X) (onePlus_mod_compatible p a X h)
    let inv := action (onePlus (inverseCorrection X d))
      (onePlus_mod_compatible p a _ (inverse_correction_allowed p a X h d))
    (inv ∘ f = id) ∧ (f ∘ inv = id) := by
  dsimp only
  have fx := onePlus_mod_compatible p a X h
  have fi := onePlus_mod_compatible p a _ (inverse_correction_allowed p a X h d)
  have equal := invisible_inverse_series p a X h d bound
  constructor
  · rw [← action_compose fi fx]
    exact ((action_eq_iff_row _ (compatible_identity p a)).mpr equal.1).trans
      (action_identity p a)
  · rw [← action_compose fx fi]
    exact ((action_eq_iff_row _ (compatible_identity p a)).mpr equal.2).trans
      (action_identity p a)

theorem onePlus_ordered_on_carrier {n : Nat} (p : Int) (a : Fin n → Nat)
    (X Y : Matrix n) (hx : Allowed (InvisibleCoefficient p a) X)
    (hy : Allowed (InvisibleCoefficient p a) Y) :
    action (onePlus (composeCorrection X Y))
      (onePlus_mod_compatible p a _ (compose_correction_allowed p a X Y hx hy)) =
    action (onePlus X) (onePlus_mod_compatible p a X hx) ∘
      action (onePlus Y) (onePlus_mod_compatible p a Y hy) := by
  rw [← action_compose]
  apply (action_eq_iff_row _ _).mpr
  rw [onePlus_product]
  exact row_refl p a _

#print axioms point_eq_iff
#print axioms action_on_generator
#print axioms action_eq_iff_row
#print axioms action_compose
#print axioms action_identity
#print axioms action_additive
#print axioms p_kernel_iff_allowed
#print axioms onePlus_inverse_on_carrier
#print axioms onePlus_ordered_on_carrier



/-! Reverse bridge: derive recovery from an arbitrary additive function,
not from a matrix presented in disguise. -/
section Reverse
variable {n : Nat} {p : Int} {a : Fin n → Nat}

def Additive (f : Carrier p a → Carrier p a) : Prop :=
  ∀ x y, f (add x y) = add (f x) (f y)

def generator (j : Fin n) : Carrier p a :=
  point fun i => if i = j then 1 else 0

private theorem add_zero (x : Carrier p a) : add x zero = x := by
  induction x using Quotient.inductionOn with
  | _ u =>
    apply congrArg point
    funext i
    exact Int.add_zero _

private theorem add_left_cancel_c {x y z : Carrier p a}
    (h : add x y = add x z) : y = z := by
  induction x using Quotient.inductionOn with
  | _ u =>
    induction y using Quotient.inductionOn with
    | _ v =>
      induction z using Quotient.inductionOn with
      | _ w =>
        apply point_eq_iff.mpr
        intro i
        have hi := (point_eq_iff.mp h) i
        change p ^ a i ∣ (u i+v i)-(u i+w i) at hi
        rwa [show (u i+v i)-(u i+w i) = v i-w i by omega] at hi

private theorem scale_zero_c (x : Carrier p a) : scale 0 x = zero := by
  induction x using Quotient.inductionOn with
  | _ u =>
    apply congrArg point
    funext i
    exact Int.zero_mul _

private theorem scale_succ_c (c : Int) (x : Carrier p a) :
    scale (c+1) x = add (scale c x) x := by
  induction x using Quotient.inductionOn with
  | _ u =>
    apply congrArg point
    funext i
    simp [Int.add_mul]

private theorem scale_neg_cancel (c : Int) (x : Carrier p a) :
    add (scale c x) (scale (-c) x) = zero := by
  induction x using Quotient.inductionOn with
  | _ u =>
    apply congrArg point
    funext i
    change c*u i + (-c)*u i = 0
    rw [← Int.add_mul, Int.add_right_neg, Int.zero_mul]

theorem additive_zero {f : Carrier p a → Carrier p a} (hf : Additive f) :
    f zero = zero := by
  apply add_left_cancel_c (x := f zero)
  calc
    add (f zero) (f zero) = f (add zero zero) := (hf _ _).symm
    _ = f zero := congrArg f (add_zero zero)
    _ = add (f zero) zero := (add_zero _).symm

private theorem additive_nat {f : Carrier p a → Carrier p a} (hf : Additive f)
    (k : Nat) (x : Carrier p a) : f (scale (k : Int) x) = scale (k : Int) (f x) := by
  induction k with
  | zero =>
    rw [show ((0 : Nat) : Int) = 0 by rfl, scale_zero_c, scale_zero_c, additive_zero hf]
  | succ k ih =>
    rw [show ((k+1 : Nat) : Int) = (k : Int)+1 by omega,
      scale_succ_c, scale_succ_c, hf, ih]

theorem additive_int_scale {f : Carrier p a → Carrier p a} (hf : Additive f)
    (c : Int) (x : Carrier p a) : f (scale c x) = scale c (f x) := by
  cases c with
  | ofNat k => exact additive_nat hf k x
  | negSucc k =>
    have h : Int.negSucc k = -((k+1 : Nat) : Int) := by
      rw [Int.negSucc_eq]; omega
    rw [h]
    apply add_left_cancel_c (x := scale ((k+1 : Nat) : Int) (f x))
    calc
      _ = add (f (scale ((k+1 : Nat) : Int) x)) (f (scale (-((k+1 : Nat) : Int)) x)) :=
        congrArg (fun q => add q (f (scale (-((k+1 : Nat) : Int)) x))) (additive_nat hf (k+1) x).symm
      _ = f (add (scale ((k+1 : Nat) : Int) x) (scale (-((k+1 : Nat) : Int)) x)) := (hf _ _).symm
      _ = f zero := congrArg f (scale_neg_cancel _ _)
      _ = zero := additive_zero hf
      _ = _ := (scale_neg_cancel _ _).symm

private def sumQ : List (Carrier p a) → Carrier p a
  | [] => zero
  | q :: qs => add q (sumQ qs)

private theorem sum_points (l : List (Vector n)) :
    (sumQ (l.map (fun v => point v)) : Carrier p a) =
      point (fun i => (l.map (fun v => v i)).sum) := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    change add (point v) (sumQ (l.map (fun u => point u))) =
      point (fun i => v i + (l.map (fun u => u i)).sum)
    rw [ih]
    rfl

private theorem additive_sum {f : Carrier p a → Carrier p a}
    (hf : Additive f) (l : List (Carrier p a)) :
    f (sumQ l) = sumQ (l.map f) := by
  induction l with
  | nil => exact additive_zero hf
  | cons q l ih => exact (hf q (sumQ l)).trans (congrArg (add (f q)) ih)

private theorem eval_identity_vector (v : Vector n) :
    evalVector (identity n) v = v := by
  funext i
  change product (identity n) (column v) i i = v i
  rw [one_mul]
  rfl

theorem generator_expansion (v : Vector n) :
    (point v : Carrier p a) =
      sumQ ((List.finRange n).map (fun j => scale (v j) (generator j))) := by
  let terms : Fin n → Vector n := fun j i => identity n i j * v j
  have each (j : Fin n) : scale (v j) (generator (p:=p) (a:=a) j) = point (terms j) := by
    apply congrArg point
    funext i
    change v j * (if i=j then 1 else 0) = identity n i j * v j
    by_cases h : i = j <;> simp [identity, scalarMatrix, h]
  have mapped : (List.finRange n).map (fun j => scale (v j) (generator (p:=p) (a:=a) j)) =
      ((List.finRange n).map terms).map (fun u => point u) := by
    rw [List.map_map]
    exact List.map_congr_left (fun j _ => each j)
  rw [mapped, sum_points]
  apply congrArg point
  funext i
  have h := congrFun (eval_identity_vector v) i
  change ((List.finRange n).map (fun j => identity n i j * v j)).sum = v i at h
  change v i = (((List.finRange n).map terms).map (fun u => u i)).sum
  rw [List.map_map]
  exact h.symm

private theorem generator_relation (j : Fin n) :
    scale (p^a j) (generator (p:=p) (a:=a) j) = zero := by
  apply point_eq_iff.mpr
  intro i
  change p^a i ∣ p^a j * (if i=j then 1 else 0) - 0
  by_cases h : i = j
  · subst i; simp
  · simp [h]

noncomputable def readMatrix (f : Carrier p a → Carrier p a) : Matrix n :=
  fun i j => (Classical.choose (Quotient.exists_rep (f (generator j)))) i

theorem read_generator (f : Carrier p a → Carrier p a) (j : Fin n) :
    (point (fun i => readMatrix f i j) : Carrier p a) = f (generator j) :=
  Classical.choose_spec (Quotient.exists_rep (f (generator j)))

theorem read_compatible {f : Carrier p a → Carrier p a} (hf : Additive f) :
    ModCompatible p a (readMatrix f) := by
  intro i j
  have h := congrArg f (generator_relation (p:=p) (a:=a) j)
  rw [additive_int_scale hf, additive_zero hf, ← read_generator f j] at h
  have hi := (point_eq_iff.mp h) i
  change p^a i ∣ p^a j * readMatrix f i j - 0 at hi
  simpa only [Int.sub_zero, Int.mul_comm] using hi

theorem read_roundtrip {f : Carrier p a → Carrier p a} (hf : Additive f) :
    action (readMatrix f) (read_compatible hf) = f := by
  funext q
  induction q using Quotient.inductionOn with
  | _ v =>
    change point (evalVector (readMatrix f) v) = f (point v)
    have h := congrArg f (generator_expansion (p:=p) (a:=a) v)
    rw [additive_sum hf] at h
    have each (j : Fin n) :
        f (scale (v j) (generator j)) = point (fun i => readMatrix f i j * v j) := by
      rw [additive_int_scale hf, ← read_generator f j]
      apply congrArg point
      funext i
      exact Int.mul_comm _ _
    have mapped : (List.finRange n).map (fun j => f (scale (v j) (generator j))) =
        ((List.finRange n).map (fun j i => readMatrix f i j * v j)).map
          (fun u => point u) := by
      rw [List.map_map]
      exact List.map_congr_left (fun j _ => each j)
    rw [List.map_map] at h
    change f (point v) = sumQ ((List.finRange n).map (fun j => f (scale (v j) (generator j)))) at h
    rw [mapped, sum_points] at h
    simp only [List.map_map] at h
    exact h.symm

theorem read_of_action {A : Matrix n} (hA : ModCompatible p a A) :
    RowCongruent p a (readMatrix (action A hA)) A :=
  (action_eq_iff_row _ hA).mp (read_roundtrip (action_additive hA))

theorem invisible_reverse (hp : p ≠ 0) (positive : ∀ j, 0 < a j)
    {f : Carrier p a → Carrier p a} (hf : Additive f)
    (kills : ∀ q, scale p q = zero → f q = zero) :
    Allowed (InvisibleCoefficient p a) (readMatrix f) := by
  apply (p_kernel_iff_allowed hp positive (read_compatible hf)).mp
  rw [read_roundtrip hf]
  exact kills

theorem invisible_carrier_exact (hp : p ≠ 0) (positive : ∀ j, 0 < a j)
    (f : Carrier p a → Carrier p a) :
    (Additive f ∧ ∀ q, scale p q = zero → f q = zero) ↔
    ∃ A : Matrix n, ∃ hA : Allowed (InvisibleCoefficient p a) A,
      action A (invisible_mod_compatible p a A hA) = f := by
  constructor
  · intro ⟨hf, hk⟩
    exact ⟨readMatrix f, invisible_reverse hp positive hf hk, read_roundtrip hf⟩
  · rintro ⟨A,hA,rfl⟩
    exact ⟨action_additive _, (p_kernel_iff_allowed hp positive _).mpr hA⟩

#print axioms additive_int_scale
#print axioms generator_expansion
#print axioms read_compatible
#print axioms read_roundtrip
#print axioms read_of_action
#print axioms invisible_carrier_exact
end Reverse



/-! Independent commutator predicates on the cyclic carrier. A group test
quantifies over two-sided inverse functions, not over matrix inverses.
The transported concrete inverse supplies existence and forces the result. -/
section Layers
open SignalY.AllDepthCenter SignalY.SecondCenterCorrespondence SignalY.HigherCenterScalar
variable {n : Nat} {p : Int} {a : Fin n → Nat}

abbrev EndFn (p : Int) (a : Fin n → Nat) := Carrier p a → Carrier p a

def Invisible (f : EndFn p a) : Prop :=
  Additive f ∧ ∀ q, scale p q = zero → f q = zero

def plusFn (f : EndFn p a) : EndFn p a := fun x => add x (f x)

def subFn (f g : EndFn p a) : EndFn p a := fun x => add (f x) (scale (-1) (g x))

def bracket (f g : EndFn p a) : EndFn p a := subFn (f ∘ g) (g ∘ f)

def isInverse (u v : EndFn p a) : Prop := v ∘ u = id ∧ u ∘ v = id

def groupReturn (f g fi gi : EndFn p a) : EndFn p a :=
  subFn (((plusFn f ∘ plusFn g) ∘ fi) ∘ gi) id

def AbstractLie : Nat → EndFn p a → Prop
  | 0 => fun f => f = fun _ => zero
  | k+1 => fun f => ∀ g, Invisible g → AbstractLie k (bracket f g)

def AbstractGroup : Nat → EndFn p a → Prop
  | 0 => fun f => f = fun _ => zero
  | k+1 => fun f => ∀ g, Invisible g →
      ∀ fi gi, isInverse (plusFn f) fi → isInverse (plusFn g) gi →
        AbstractGroup k (groupReturn f g fi gi)

abbrev admittedAction (A : Matrix n) (h : Admitted p a A) : EndFn p a :=
  action A (invisible_mod_compatible p a A h)

theorem invisible_action (hp : p ≠ 0) (pos : ∀ j, 0 < a j)
    (A : Matrix n) (h : Admitted p a A) : Invisible (admittedAction A h) :=
  ⟨action_additive _, (p_kernel_iff_allowed hp pos _).mpr h⟩

private theorem compatible_add {A B : Matrix n}
    (hA : ModCompatible p a A) (hB : ModCompatible p a B) :
    ModCompatible p a (matAdd A B) := by
  intro i j
  change p^a i ∣ (A i j+B i j)*p^a j
  rw [Int.add_mul]
  exact Int.dvd_add (hA i j) (hB i j)

private theorem compatible_sub {A B : Matrix n}
    (hA : ModCompatible p a A) (hB : ModCompatible p a B) :
    ModCompatible p a (matSub A B) := by
  intro i j
  change p^a i ∣ (A i j-B i j)*p^a j
  rw [Int.sub_mul]
  exact Int.dvd_sub (hA i j) (hB i j)

private theorem action_mat_add {A B : Matrix n}
    (hA : ModCompatible p a A) (hB : ModCompatible p a B) :
    action (matAdd A B) (compatible_add hA hB) =
      fun x => add (action A hA x) (action B hB x) := by
  funext q
  induction q using Quotient.inductionOn with
  | _ x =>
    apply congrArg point
    funext i
    change product (matAdd A B) (column x) i i =
      product A (column x) i i + product B (column x) i i
    rw [product_add_left]
    rfl

private theorem action_mat_sub {A B : Matrix n}
    (hA : ModCompatible p a A) (hB : ModCompatible p a B) :
    action (matSub A B) (compatible_sub hA hB) =
      subFn (action A hA) (action B hB) := by
  funext q
  induction q using Quotient.inductionOn with
  | _ x =>
    apply congrArg point
    funext i
    change product (matSub A B) (column x) i i =
      product A (column x) i i + (-1)*product B (column x) i i
    rw [product_sub_left]
    change product A (column x) i i - product B (column x) i i =
      product A (column x) i i + (-1)*product B (column x) i i
    omega

private theorem compatible_zero : ModCompatible p a (matZero n) := by
  intro i j
  simp [matZero]

private theorem zero_list {α : Type} (l : List α) :
    (l.map (fun _ => (0:Int))).sum = 0 := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [ih]

private theorem action_zero : action (matZero n) (compatible_zero (p:=p) (a:=a)) =
    fun _ => zero := by
  funext q
  induction q using Quotient.inductionOn with
  | _ x =>
    apply congrArg point
    funext i
    simp [evalVector,product,matZero,zero_list]

theorem action_trivial_iff {A : Matrix n} (hA : ModCompatible p a A) :
    (action A hA = fun _ => zero) ↔ RowZero p a A := by
  rw [← action_zero, action_eq_iff_row]
  constructor <;> intro h i j <;> simpa [matZero] using h i j

private theorem actOnePlus (X : Matrix n) (hx : Admitted p a X) :
    action (onePlus X) (onePlus_mod_compatible p a X hx) = plusFn (admittedAction X hx) := by
  have hi := compatible_identity p a
  have hX := invisible_mod_compatible p a X hx
  have equal : RowCongruent p a (onePlus X) (matAdd (identity n) X) := by
    rw [onePlus_as_add]
    exact row_refl p a _
  rw [(action_eq_iff_row _ (compatible_add hi hX)).mpr equal, action_mat_add hi hX, action_identity p a]
  rfl

private theorem admittedBracket {A B : Matrix n}
    (hA : Admitted p a A) (hB : Admitted p a B) : Admitted p a (commutator A B) := by
  have h := lowers_weaken (e:=1) (by decide) (lowers_mul p a 1 1 A B hA hB)
  have k := lowers_weaken (e:=1) (by decide) (lowers_mul p a 1 1 B A hB hA)
  exact fun i j => Int.dvd_sub (h i j) (k i j)

theorem actBracket {A B : Matrix n} (hA : Admitted p a A) (hB : Admitted p a B) :
    admittedAction (commutator A B) (admittedBracket hA hB) =
      bracket (admittedAction A hA) (admittedAction B hB) := by
  have ha := invisible_mod_compatible p a A hA
  have hb := invisible_mod_compatible p a B hB
  change action (matSub (product A B) (product B A))
    (compatible_sub (mod_compatible_product ha hb) (mod_compatible_product hb ha)) = _
  rw [action_mat_sub (mod_compatible_product ha hb) (mod_compatible_product hb ha),
    action_compose ha hb, action_compose hb ha]
  rfl

abbrev inverseFn (X : Matrix n) (hX : Admitted p a X) (d : Nat) : EndFn p a :=
  action (onePlus (inverseCorrection X d))
    (onePlus_mod_compatible p a _ (inverse_correction_allowed p a X hX d))

theorem inverseFn_valid (X : Matrix n) (hX : Admitted p a X)
    (d : Nat) (hd : ∀ i, a i ≤ d+1) :
    isInverse (plusFn (admittedAction X hX)) (inverseFn X hX d) := by
  rw [← actOnePlus X hX]
  exact onePlus_inverse_on_carrier p a X hX d hd

theorem inverse_unique {u f g : EndFn p a} (hf : isInverse u f) (hg : isInverse u g) :
    f = g := by
  funext x
  calc
    f x = f (u (g x)) := congrArg f (congrFun hg.2 x).symm
    _ = g x := congrFun hf.1 (g x)

theorem actReturn {A B : Matrix n} (hA : Admitted p a A) (hB : Admitted p a B) (d : Nat) :
    admittedAction (discrepancy A B d) (concrete_discrepancy_allowed p a A B hA hB d) =
    groupReturn (admittedAction A hA) (admittedAction B hB)
      (inverseFn A hA d) (inverseFn B hB d) := by
  have ha := onePlus_mod_compatible p a A hA
  have hb := onePlus_mod_compatible p a B hB
  have hi := onePlus_mod_compatible p a _ (inverse_correction_allowed p a A hA d)
  have hj := onePlus_mod_compatible p a _ (inverse_correction_allowed p a B hB d)
  change action (matSub (product (product (product (onePlus A) (onePlus B))
      (onePlus (inverseCorrection A d))) (onePlus (inverseCorrection B d))) (identity n))
    (compatible_sub (mod_compatible_product (mod_compatible_product
      (mod_compatible_product ha hb) hi) hj) (compatible_identity p a)) = _
  have hab := mod_compatible_product ha hb
  have habi := mod_compatible_product hab hi
  rw [action_mat_sub (mod_compatible_product habi hj) (compatible_identity p a),
    action_compose habi hj, action_compose hab hi, action_compose ha hb,
    actOnePlus A hA, actOnePlus B hB, action_identity p a]
  rfl

theorem transport_lie_all_depths (hp : p ≠ 0) (pos : ∀ i, 0 < a i)
    (k : Nat) (A : Matrix n) (hA : Admitted p a A) :
    AbstractLie k (admittedAction A hA) ↔ LieLayer p a k A := by
  induction k generalizing A with
  | zero => exact action_trivial_iff _
  | succ k ih =>
    constructor
    · intro h B hB
      have next := h _ (invisible_action hp pos B hB)
      rw [← actBracket hA hB] at next
      exact (ih _ _).mp next
    · intro h f hf
      obtain ⟨B,hB,rfl⟩ := (invisible_carrier_exact hp pos f).mp hf
      rw [← actBracket hA hB]
      exact (ih _ _).mpr (h B hB)

theorem transport_group_all_depths (hp : p ≠ 0) (pos : ∀ i, 0 < a i)
    (d : Nat) (hd : ∀ i, a i ≤ d+1) (k : Nat) (A : Matrix n) (hA : Admitted p a A) :
    AbstractGroup k (admittedAction A hA) ↔ GroupLayer p a d k A := by
  induction k generalizing A with
  | zero => exact action_trivial_iff _
  | succ k ih =>
    constructor
    · intro h B hB
      have next := h _ (invisible_action hp pos B hB) _ _
        (inverseFn_valid A hA d hd) (inverseFn_valid B hB d hd)
      rw [← actReturn hA hB d] at next
      exact (ih _ _).mp next
    · intro h f hf fi gi hfi hgi
      obtain ⟨B,hB,rfl⟩ := (invisible_carrier_exact hp pos f).mp hf
      rw [inverse_unique hfi (inverseFn_valid A hA d hd),
          inverse_unique hgi (inverseFn_valid B hB d hd), ← actReturn hA hB d]
      exact (ih _ _).mpr (h B hB)

theorem abstract_group_iff_lie_all_depths (hp : p ≠ 0) (pos : ∀ i, 0 < a i)
    (d : Nat) (hd : ∀ i, a i ≤ d+1) (k : Nat) (f : EndFn p a) (hf : Invisible f) :
    AbstractGroup k f ↔ AbstractLie k f := by
  obtain ⟨A,hA,rfl⟩ := (invisible_carrier_exact hp pos f).mp hf
  exact (transport_group_all_depths hp pos d hd k A hA).trans
    ((group_iff_lie_all_depths p hp a d hd k A hA).trans
      (transport_lie_all_depths hp pos k A hA).symm)

#print axioms inverse_unique
#print axioms actBracket
#print axioms actReturn
#print axioms transport_lie_all_depths
#print axioms transport_group_all_depths
#print axioms abstract_group_iff_lie_all_depths
end Layers



/-! The remainder gate is defined solely by two-sided composition of
functions on the cyclic carrier. It is not a row precision definition. -/
section ScalarTransport
open SignalY.AllDepthCenter SignalY.AllDepthAnnihilator SignalY.HigherCenterScalar
variable {n : Nat} {p : Int} {a : Fin n → Nat}

def AbstractAnnihilator : Nat → EndFn p a → Prop
  | 0 => fun f => f = fun _ => zero
  | k+1 => fun f => ∀ g, Invisible g →
      AbstractAnnihilator k (f ∘ g) ∧ AbstractAnnihilator k (g ∘ f)

def ScalarAction (s : Int) : EndFn p a := scale s

def AbstractScalarRemainder (k : Nat) (f : EndFn p a) : Prop :=
  ∃ s : Int, p ∣ s ∧ AbstractAnnihilator k (subFn f (ScalarAction s))

theorem transport_annihilator (hp : p ≠ 0) (pos : ∀ i, 0 < a i)
    (k : Nat) (A : Matrix n) (hA : ModCompatible p a A) :
    AbstractAnnihilator k (action A hA) ↔ J p a k A := by
  induction k generalizing A with
  | zero => exact action_trivial_iff hA
  | succ k ih =>
    constructor
    · intro h B hB
      have hb := invisible_mod_compatible p a B hB
      have pair := h (admittedAction B hB) (invisible_action hp pos B hB)
      change AbstractAnnihilator k (action A hA ∘ action B hb) ∧
        AbstractAnnihilator k (action B hb ∘ action A hA) at pair
      rw [← action_compose hA hb, ← action_compose hb hA] at pair
      exact ⟨(ih _ _).mp pair.1, (ih _ _).mp pair.2⟩
    · intro h f hf
      obtain ⟨B,hB,rfl⟩ := (invisible_carrier_exact hp pos f).mp hf
      have hb := invisible_mod_compatible p a B hB
      change AbstractAnnihilator k (action A hA ∘ action B hb) ∧
        AbstractAnnihilator k (action B hb ∘ action A hA)
      rw [← action_compose hA hb, ← action_compose hb hA]
      have pair := h B hB
      exact ⟨(ih _ _).mpr pair.1, (ih _ _).mpr pair.2⟩

theorem scalar_compatible (s : Int) : ModCompatible p a (scalarMatrix (n:=n) s) := by
  intro i j
  by_cases hij : i = j
  · subst j
    simp [scalarMatrix, Int.mul_comm s]
  · simp [scalarMatrix,hij]

theorem scalar_action_exact (s : Int) :
    action (scalarMatrix s) (scalar_compatible (p:=p) (a:=a) s) = ScalarAction s := by
  funext q
  induction q using Quotient.inductionOn with
  | _ v =>
    apply congrArg point
    funext i
    change product (scalarMatrix s) (column v) i i = s * v i
    rw [product_scalar_left]
    rfl

/-- Same scalar and same depth: subtracting integer multiplication
on the carrier corresponds to subtracting the scalar matrix. -/
theorem transport_scalar_remainder (hp : p ≠ 0) (pos : ∀ i, 0 < a i)
    (m : Fin n) (hm : ∀ i, a i ≤ a m) (k : Nat)
    (A : Matrix n) (hA : ModCompatible p a A) :
    AbstractScalarRemainder k (action A hA) ↔ ScalarRemainder p a m k A := by
  have same (s : Int) :
      AbstractAnnihilator k (subFn (action A hA) (ScalarAction s)) ↔
        OnJ p a m k (matSub A (scalarMatrix s)) := by
    rw [← scalar_action_exact (p:=p) (a:=a) s,
        ← action_mat_sub hA (scalar_compatible s)]
    exact (transport_annihilator hp pos k _ _).trans
      (annihilator_exact_all_depths p hp a m hm k _)
  constructor
  · rintro ⟨s,hp',h⟩
    exact ⟨s,hp',(same s).mp h⟩
  · rintro ⟨s,hp',h⟩
    exact ⟨s,hp',(same s).mpr h⟩

/-- Intrinsic positive-depth classification; no chosen matrix appears
in the statement. Depth zero remains equality with the zero function. -/
theorem abstract_layers_iff_scalar (hp : p ≠ 0) (pos : ∀ i, 0 < a i)
    (m : Fin n) (hm : ∀ i, a i ≤ a m) (d : Nat) (hd : ∀ i, a i ≤ d+1)
    (k : Nat) (f : EndFn p a) (hf : Invisible f) :
    (AbstractGroup (k+1) f ↔ AbstractScalarRemainder (k+1) f) ∧
    (AbstractLie (k+1) f ↔ AbstractScalarRemainder (k+1) f) := by
  obtain ⟨A,hA,rfl⟩ := (invisible_carrier_exact hp pos f).mp hf
  have h := joint_layer_and_scalar p hp a m hm d hd k A hA
  have back := (transport_scalar_remainder hp pos m hm (k+1) A
    (invisible_mod_compatible p a A hA)).symm
  exact ⟨(transport_group_all_depths hp pos d hd (k+1) A hA).trans
    (h.1.trans (h.2.2.trans back)),
    (transport_lie_all_depths hp pos (k+1) A hA).trans
      (h.2.1.trans (h.2.2.trans back))⟩

#print axioms transport_annihilator
#print axioms scalar_action_exact
#print axioms transport_scalar_remainder
#print axioms abstract_layers_iff_scalar
end ScalarTransport



/-! Exact scalar precision: two scalar choices for the same map are
compared by subtracting their remainders, not by choosing representatives. -/
section ScalarPrecision
open SignalY.AllDepthAnnihilator
variable {n : Nat} {p : Int} {a : Fin n → Nat}

private theorem scalar_matrix_precision (m : Fin n) (hm : ∀ i, a i ≤ a m)
    (k : Nat) (s : Int) :
    OnJ p a m k (scalarMatrix s) ↔ p^(a m-k) ∣ s := by
  have atMax : precision a m k m m = a m-k := by simp [precision,height_max]
  constructor
  · intro h
    simpa [atMax,scalarMatrix] using h m m
  · intro h i j
    by_cases eq : i = j
    · subst j
      have q := precision_diag_mono hm (hm i) k
      rw [atMax] at q
      simpa [scalarMatrix] using Int.dvd_trans (SignalY.HigherCenterScalar.pow_le_dvd p q) h
    · simp [scalarMatrix,eq]

theorem scalar_annihilator_exact (hp : p ≠ 0) (pos : ∀ i, 0 < a i)
    (m : Fin n) (hm : ∀ i, a i ≤ a m) (k : Nat) (s : Int) :
    AbstractAnnihilator k (ScalarAction (p:=p) (a:=a) s) ↔ p^(a m-k) ∣ s := by
  rw [← scalar_action_exact (p:=p) (a:=a) s]
  exact (transport_annihilator hp pos k _ _).trans
    ((annihilator_exact_all_depths p hp a m hm k _).trans (scalar_matrix_precision m hm k s))

private theorem cancel_remainders_point (q y : Carrier p a) (s t : Int) :
    add (add y (scale (-1) (scale s q)))
      (scale (-1) (add y (scale (-1) (scale t q)))) = scale (t-s) q := by
  induction q using Quotient.inductionOn with
  | _ v =>
    induction y using Quotient.inductionOn with
    | _ w =>
      apply congrArg point
      funext i
      change w i + (-1)*(s*v i) + (-1)*(w i+(-1)*(t*v i)) = (t-s)*v i
      simp only [Int.neg_mul, Int.one_mul, Int.sub_mul]
      omega

theorem subtract_scalar_remainders (f : EndFn p a) (s t : Int) :
    subFn (subFn f (ScalarAction s)) (subFn f (ScalarAction t)) = ScalarAction (t-s) := by
  funext q
  exact cancel_remainders_point q (f q) s t

def SameRemainderClass (k : Nat) (f : EndFn p a) (s t : Int) : Prop :=
  AbstractAnnihilator k (subFn (subFn f (ScalarAction s)) (subFn f (ScalarAction t)))

/-- The maximal exponent alone controls the ambiguity. This is an exact
two-way result at every depth, also at and beyond saturation. -/
theorem scalar_witness_same_class_iff (hp : p ≠ 0) (pos : ∀ i, 0 < a i)
    (m : Fin n) (hm : ∀ i, a i ≤ a m) (k : Nat) (f : EndFn p a) (s t : Int) :
    SameRemainderClass k f s t ↔ p^(a m-k) ∣ t-s := by
  unfold SameRemainderClass
  rw [subtract_scalar_remainders]
  exact scalar_annihilator_exact hp pos m hm k _

theorem scalar_witness_classes_equivalence (hp : p ≠ 0) (pos : ∀ i, 0 < a i)
    (m : Fin n) (hm : ∀ i, a i ≤ a m) (k : Nat) (f : EndFn p a) :
    Equivalence (SameRemainderClass k f) := by
  let h := scalar_witness_same_class_iff hp pos m hm k f
  constructor
  · intro s
    exact (h s s).mpr (by simp)
  · intro s t same
    apply (h t s).mpr
    rw [show s-t = -(t-s) by omega, Int.dvd_neg]
    exact (h s t).mp same
  · intro r s t rs st
    apply (h r t).mpr
    rw [show t-r = (t-s)+(s-r) by omega]
    exact Int.dvd_add ((h s t).mp st) ((h r s).mp rs)

theorem scalar_witness_saturates (hp : p ≠ 0) (pos : ∀ i, 0 < a i)
    (m : Fin n) (hm : ∀ i, a i ≤ a m) (k : Nat) (hk : a m ≤ k)
    (f : EndFn p a) (s t : Int) :
    SameRemainderClass k f s t := by
  apply (scalar_witness_same_class_iff hp pos m hm k f s t).mpr
  simp [Nat.sub_eq_zero_of_le hk]

#print axioms scalar_annihilator_exact
#print axioms subtract_scalar_remainders
#print axioms scalar_witness_same_class_iff
#print axioms scalar_witness_classes_equivalence
#print axioms scalar_witness_saturates
end ScalarPrecision



/-! The orbit class has one retained integer residue, even for a signed base. -/
section CanonicalScalar
variable {n : Nat} {p : Int} {a : Fin n → Nat}

def scalarModulus (p : Int) (M k : Nat) : Int := ((p^(M-k)).natAbs : Int)

def canonicalScalar (p : Int) (M k : Nat) (s : Int) : Int :=
  s % scalarModulus p M k

theorem scalar_modulus_positive (hp : p ≠ 0) (M k : Nat) :
    0 < scalarModulus p M k := by
  have hn : p^(M-k) ≠ 0 := Int.pow_ne_zero hp
  have h := Int.natAbs_pos.mpr hn
  exact Int.ofNat_lt.mpr h

theorem canonical_scalar_range (hp : p ≠ 0) (M k : Nat) (s : Int) :
    0 ≤ canonicalScalar p M k s ∧ canonicalScalar p M k s < scalarModulus p M k := by
  have h := scalar_modulus_positive hp M k
  exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ h⟩

/-- Equality of the retained residues characterizes the original orbit class. -/
theorem canonical_scalar_eq_iff (hp : p ≠ 0) (pos : ∀ i, 0 < a i)
    (m : Fin n) (hm : ∀ i, a i ≤ a m) (k : Nat)
    (f : EndFn p a) (s t : Int) :
    SameRemainderClass k f s t ↔ canonicalScalar p (a m) k s = canonicalScalar p (a m) k t := by
  rw [scalar_witness_same_class_iff hp pos m hm, canonicalScalar, canonicalScalar]
  rw [eq_comm, Int.emod_eq_emod_iff_emod_sub_eq_zero]
  exact Int.natAbs_dvd.symm.trans ⟨Int.emod_eq_zero_of_dvd, Int.dvd_of_emod_eq_zero⟩

theorem canonical_scalar_exists_unique (hp : p ≠ 0) (pos : ∀ i, 0 < a i)
    (m : Fin n) (hm : ∀ i, a i ≤ a m) (k : Nat)
    (f : EndFn p a) (s : Int) :
    ∃ r, 0 ≤ r ∧ r < scalarModulus p (a m) k ∧ SameRemainderClass k f s r ∧
      ∀ t, 0 ≤ t → t < scalarModulus p (a m) k → SameRemainderClass k f s t → t = r := by
  let r := canonicalScalar p (a m) k s
  have hr := canonical_scalar_range hp (a m) k s
  refine ⟨r,hr.1,hr.2,?_,?_⟩
  · apply (canonical_scalar_eq_iff hp pos m hm k f s r).mpr
    exact (Int.emod_eq_of_lt hr.1 hr.2).symm
  · intro t ht hlt hsame
    have h := (canonical_scalar_eq_iff hp pos m hm k f s t).mp hsame
    exact (Int.emod_eq_of_lt ht hlt).symm.trans h.symm

theorem canonical_scalar_saturates (p : Int) (M k : Nat) (hk : M ≤ k) (s : Int) :
    canonicalScalar p M k s = 0 := by
  simp [canonicalScalar,scalarModulus,Nat.sub_eq_zero_of_le hk]

#print axioms scalar_modulus_positive
#print axioms canonical_scalar_range
#print axioms canonical_scalar_eq_iff
#print axioms canonical_scalar_exists_unique
#print axioms canonical_scalar_saturates
end CanonicalScalar


/-! Coarsening the retained scalar class commutes with canonical recovery. -/
section ScalarProjection
variable {n : Nat} {p : Int} {a : Fin n → Nat}

theorem scalar_modulus_dvd_of_depth_le (p : Int) (M : Nat) {k l : Nat} (hkl : k ≤ l) :
    scalarModulus p M l ∣ scalarModulus p M k := by
  unfold scalarModulus
  apply Int.natAbs_dvd.mpr
  exact Int.dvd_trans (SignalY.HigherCenterScalar.pow_le_dvd p (show M-l ≤ M-k by omega))
    Int.dvd_natAbs_self

theorem canonical_scalar_project (p : Int) (M : Nat) {k l : Nat} (hkl : k ≤ l) (s : Int) :
    canonicalScalar p M l (canonicalScalar p M k s) = canonicalScalar p M l s :=
  Int.emod_emod_of_dvd s (scalar_modulus_dvd_of_depth_le p M hkl)

theorem canonical_scalar_identity (p : Int) (M k : Nat) (s : Int) :
    canonicalScalar p M k (canonicalScalar p M k s) = canonicalScalar p M k s :=
  canonical_scalar_project p M (Nat.le_refl k) s

theorem canonical_scalar_project_compose (p : Int) (M : Nat) {k l j : Nat}
    (hkl : k ≤ l) (hlj : l ≤ j) (s : Int) :
    canonicalScalar p M j (canonicalScalar p M l (canonicalScalar p M k s)) =
      canonicalScalar p M j s := by
  rw [canonical_scalar_project p M hkl, canonical_scalar_project p M hlj]

theorem scalar_class_coarsens (hp : p ≠ 0) (pos : ∀ i, 0 < a i)
    (m : Fin n) (hm : ∀ i, a i ≤ a m) {k l : Nat} (hkl : k ≤ l)
    (f : EndFn p a) (s t : Int) (h : SameRemainderClass k f s t) :
    SameRemainderClass l f s t := by
  apply (canonical_scalar_eq_iff hp pos m hm l f s t).mpr
  have he := (canonical_scalar_eq_iff hp pos m hm k f s t).mp h
  rw [← canonical_scalar_project p (a m) hkl s,
      ← canonical_scalar_project p (a m) hkl t,he]

#print axioms scalar_modulus_dvd_of_depth_le
#print axioms canonical_scalar_project
#print axioms canonical_scalar_identity
#print axioms canonical_scalar_project_compose
#print axioms scalar_class_coarsens
end ScalarProjection

end SignalY.CyclicSumBridge

