import SignalY.AmbientCentralInvariance

/-! §7.329.1: row-residue model of one-step terminal reduction. Exponent
zero keeps the indexing but represents a trivial (deleted) summand. -/
namespace SignalY.ExactTerminalReduction
open SignalY.SecondCenterCoefficients SignalY.SecondCenterMatrixReturns
open SignalY.SecondCenterGroupDiscrepancy SignalY.SecondCenterCorrespondence
open SignalY.HigherCenterScalar SignalY.AllDepthCenter

def lower {n : Nat} (a : Fin n → Nat) (i : Fin n) := a i-1

theorem depth_unchanged {n : Nat} (a : Fin n → Nat) (pos : ∀ i, 0<a i) (i j : Fin n) :
    lower a i+1-lower a j = a i+1-a j := by
  have hi := pos i
  have hj := pos j
  unfold lower
  omega

theorem admitted_unchanged {n : Nat} (p : Int) (a : Fin n → Nat)
    (pos : ∀ i, 0<a i) (N : Matrix n) :
    Admitted p (lower a) N ↔ Admitted p a N := by
  change (∀ i j, p^(lower a i+1-lower a j) ∣ N i j) ↔ _
  simp only [depth_unchanged a pos]
  rfl

theorem terminal_coordinate {p : Int} (hp : p ≠ 0) {a : Nat} (ha : 0<a) (x : Int) :
    p^(a-1) ∣ x ↔ p^a ∣ p*x := by
  have he : p^a = p*p^(a-1) := by
    calc
      p^a = p^(a-1+1) := congrArg (fun k : Nat => p^k) (by omega)
      _ = p*p^(a-1) := by rw [Int.pow_succ,Int.mul_comm]
  rw [he]
  constructor
  · exact Int.mul_dvd_mul (Int.dvd_refl p)
  · rintro ⟨w,hw⟩
    rw [Int.mul_assoc] at hw
    exact ⟨w,Int.eq_of_mul_eq_mul_left hp hw⟩

theorem lower_row_congruent {n : Nat} (p : Int) (a : Fin n → Nat) {X Y : Matrix n}
    (h : RowCongruent p a X Y) : RowCongruent p (lower a) X Y :=
  fun i j => Int.dvd_trans (pow_le_dvd p (Nat.sub_le ..)) (h i j)

theorem row_zero_reduces {n : Nat} (p : Int) (a : Fin n → Nat) {X : Matrix n}
    (h : RowZero p a X) : RowZero p (lower a) X :=
  fun i j => Int.dvd_trans (pow_le_dvd p (Nat.sub_le ..)) (h i j)

def colMatrix {n : Nat} (x : Fin n → Int) : Matrix n := fun i _ => x i

theorem vector_terminal_fibre {n : Nat} (p : Int) (hp : p ≠ 0) (a : Fin n → Nat)
    (pos : ∀ i, 0<a i) (x y : Fin n → Int) :
    (∀ i, p^lower a i ∣ x i-y i) ↔ (∀ i, p^a i ∣ p*(x i-y i)) :=
  ⟨fun h i => (terminal_coordinate hp (pos i) _).1 (h i),
    fun h i => (terminal_coordinate hp (pos i) _).2 (h i)⟩

/-- The same integer matrix acts on projected vectors; replacing the
input by any representative in its terminal fibre gives the same output. -/
theorem reduced_action_well_defined {n : Nat} (p : Int) (a : Fin n → Nat) (pos : ∀ i, 0<a i)
    (N : Matrix n) (hn : Admitted p a N) (x y : Fin n → Int)
    (xy : ∀ i, p^lower a i ∣ x i-y i) :
    RowCongruent p (lower a) (product N (colMatrix x)) (product N (colMatrix y)) :=
  row_mul_right (fun i _ => xy i)
    (invisible_mod_compatible p (lower a) N ((admitted_unchanged p a pos N).2 hn))

abbrev Rep {n : Nat} (p : Int) (a : Fin n → Nat) := {N : Matrix n // Admitted p a N}

def rowSetoid {n : Nat} (p : Int) (a : Fin n → Nat) : Setoid (Rep p a) where
  r x y := RowCongruent p a x.val y.val
  iseqv := ⟨fun x => row_refl p a x.val, fun h => row_symm h,fun h j => row_trans h j⟩

abbrev RingClass {n : Nat} (p : Int) (a : Fin n → Nat) := Quotient (rowSetoid p a)

def cls {n : Nat} (p : Int) (a : Fin n → Nat) (N : Matrix n) (h : Admitted p a N) :
    RingClass p a := Quotient.mk (rowSetoid p a) ⟨N,h⟩

def zeroClass {n : Nat} (p : Int) (a : Fin n → Nat) : RingClass p a :=
  cls p a (matZero n) (fun _ _ => Int.dvd_zero _)

def reduce {n : Nat} (p : Int) (a : Fin n → Nat) (pos : ∀ i, 0<a i) :
    RingClass p a → RingClass p (lower a) :=
  Quotient.lift (fun x : Rep p a =>
    cls p (lower a) x.val ((admitted_unchanged p a pos _).2 x.property))
    (fun _ _ h => Quotient.sound (lower_row_congruent p a h))

theorem reduction_onto {n : Nat} (p : Int) (a : Fin n → Nat) (pos : ∀ i, 0<a i) :
    Function.Surjective (reduce p a pos) := by
  intro x
  induction x using Quotient.inductionOn with
  | h x =>
    exact ⟨cls p a x.val ((admitted_unchanged p a pos _).1 x.property),rfl⟩

def scale {n : Nat} (p : Int) (N : Matrix n) : Matrix n := fun i j => p*N i j

theorem reduce_kernel {n : Nat} (p : Int) (hp : p ≠ 0) (a : Fin n → Nat)
    (pos : ∀ i, 0<a i) (N : Matrix n) (h : Admitted p a N) :
    reduce p a pos (cls p a N h) = zeroClass p (lower a) ↔ RowZero p a (scale p N) := by
  constructor
  · intro he i j
    have he' : RowCongruent p (lower a) N (matZero n) := Quotient.exact he
    exact (terminal_coordinate hp (pos i) _).1 (by simpa [matZero,lower] using he' i j)
  · intro ht
    apply Quotient.sound
    intro i j
    simpa [matZero,lower] using (terminal_coordinate hp (pos i) (N i j)).2 (ht i j)

theorem kernel_is_terminal_image {n : Nat} (p : Int) (hp : p ≠ 0) (a : Fin n → Nat)
    (pos : ∀ i, 0<a i) (N : Matrix n) (hn : Admitted p a N) :
    reduce p a pos (cls p a N hn) = zeroClass p (lower a) ↔
    ∀ x : Fin n → Int, RowZero p a (scale p (product N (colMatrix x))) := by
  rw [reduce_kernel p hp a pos N hn]
  constructor
  · intro H x
    have hh : RowCongruent p a (scale p N) (matZero n) := by
      intro i j
      simpa [matZero] using H i j
    have hc := row_mul_left hh (colMatrix x)
    intro i j
    change p^a i ∣ p*product N (colMatrix x) i j
    have hscale : product (scale p N) (colMatrix x) i j = p*product N (colMatrix x) i j := by
      unfold product
      change ((List.finRange n).map (fun k => (p*N i k)*x k)).sum =
        p*((List.finRange n).map (fun k => N i k*x k)).sum
      simp only [Int.mul_assoc]
      induction List.finRange n with
      | nil => simp
      | cons k ks ih => simp only [List.map_cons,List.sum_cons,ih,Int.mul_add]
    have hz (r s : Fin n) : product (matZero n) (colMatrix x) r s = 0 := by
      unfold product matZero
      simp only [Int.zero_mul]
      induction List.finRange n with
      | nil => rfl
      | cons k ks ih => simp [ih]
    simpa [hscale,hz] using hc i j
  · intro H i j
    let x : Fin n → Int := fun k => if k=j then 1 else 0
    have entry : product N (colMatrix x) i j = N i j := by
      let E := elementary j j 1
      have eq : ∀ k, colMatrix x k j = E k j := by
        intro k
        simp [colMatrix,x,E,elementary]
      calc
        _ = product N E i j := by unfold product; simp only [eq]
        _ = _ := by simp [E,product_right_elementary]
    have h := H x i j
    change p^a i ∣ p*product N (colMatrix x) i j at h
    rwa [entry] at h

theorem lie_center_reduces {n : Nat} (p : Int) (a : Fin n → Nat)
    (pos : ∀ i, 0<a i) (k : Nat) (N : Matrix n) :
    LieLayer p a k N → LieLayer p (lower a) k N := by
  induction k generalizing N with
  | zero => exact row_zero_reduces p a
  | succ k ih =>
    intro h X hx
    exact ih _ (h X ((admitted_unchanged p a pos X).1 hx))

theorem group_center_reduces {n : Nat} (p : Int) (a : Fin n → Nat)
    (pos : ∀ i, 0<a i) (d k : Nat) (N : Matrix n) :
    GroupLayer p a d k N → GroupLayer p (lower a) d k N := by
  induction k generalizing N with
  | zero => exact row_zero_reduces p a
  | succ k ih =>
    intro h X hx
    exact ih _ (h X ((admitted_unchanged p a pos X).1 hx))

section Operations
variable {n : Nat} {p : Int} {a : Fin n → Nat}

private theorem add_congr {A B C D : Matrix n} (h : RowCongruent p a A B)
    (k : RowCongruent p a C D) : RowCongruent p a (matAdd A C) (matAdd B D) := by
  intro i j
  have eq : matAdd A C i j-matAdd B D i j = (A i j-B i j)+(C i j-D i j) := by
    unfold matAdd; omega
  rw [eq]
  exact Int.dvd_add (h i j) (k i j)

private theorem neg_congr {A B : Matrix n} (h : RowCongruent p a A B) :
    RowCongruent p a (matNeg A) (matNeg B) := by
  intro i j
  change p^a i ∣ -A i j - -B i j
  rw [show -A i j - -B i j = -(A i j-B i j) by omega,Int.dvd_neg]
  exact h i j

private theorem mul_congr {A B C D : Matrix n} (h : RowCongruent p a A B)
    (k : RowCongruent p a C D) (hb : ModCompatible p a B) :
    RowCongruent p a (product A C) (product B D) :=
  row_trans (row_mul_left h C) (row_mul_right k hb)

private theorem geom_congr {A B : Matrix n} (h : RowCongruent p a A B)
    (hb : ModCompatible p a B) (d : Nat) : RowCongruent p a (geom A d) (geom B d) := by
  induction d with
  | zero => exact row_refl p a _
  | succ d ih => exact add_congr (row_refl p a _) (mul_congr h ih hb)

private theorem inverse_congr {A B : Matrix n} (h : RowCongruent p a A B)
    (hb : Admitted p a B) (d : Nat) :
    RowCongruent p a (inverseCorrection A d) (inverseCorrection B d) := by
  have hc := invisible_mod_compatible p a _ (lowers_neg (d := 1) hb)
  exact mul_congr (neg_congr h) (geom_congr (neg_congr h) hc d) hc

private def binary (op : Matrix n → Matrix n → Matrix n)
    (closed : ∀ A B, Admitted p a A → Admitted p a B → Admitted p a (op A B))
    (congruent : ∀ A B C D, Admitted p a B → RowCongruent p a A B →
      RowCongruent p a C D → RowCongruent p a (op A C) (op B D)) :
    RingClass p a → RingClass p a → RingClass p a :=
  fun q r => Quotient.liftOn₂ q r (fun x y => cls p a (op x.val y.val) (closed _ _ x.property y.property))
    (fun x y u v h k => Quotient.sound (congruent x.val u.val y.val v.val u.property h k))

def ringAdd (p : Int) (a : Fin n → Nat) : RingClass p a → RingClass p a → RingClass p a :=
  binary matAdd (fun _ _ => lowers_add (d := 1)) (fun _ _ _ _ _ => add_congr)

def ringMul (p : Int) (a : Fin n → Nat) : RingClass p a → RingClass p a → RingClass p a :=
  binary product (fun A B h k => lowers_weaken (e := 1) (by decide : 1 ≤ 2)
    (lowers_mul p a 1 1 A B h k)) (fun _ B _ _ hb h k =>
      mul_congr h k (invisible_mod_compatible p a B hb))

def adjMul (p : Int) (a : Fin n → Nat) : RingClass p a → RingClass p a → RingClass p a :=
  binary composeCorrection (compose_correction_allowed p a)
    (fun _ B _ _ hb h k => add_congr (add_congr h k)
      (mul_congr h k (invisible_mod_compatible p a B hb)))

def adjInv (p : Int) (a : Fin n → Nat) (d : Nat) : RingClass p a → RingClass p a :=
  Quotient.lift (fun x : Rep p a =>
    cls p a (inverseCorrection x.val d) (inverse_correction_allowed p a _ x.property d))
    (fun _ y h => Quotient.sound (inverse_congr h y.property d))

theorem adj_inv_laws (p : Int) (a : Fin n → Nat) (d : Nat) (bound : ∀ j, a j ≤ d+1)
    (q : RingClass p a) :
    adjMul p a q (adjInv p a d q) = zeroClass p a ∧
    adjMul p a (adjInv p a d q) q = zeroClass p a := by
  induction q using Quotient.inductionOn with
  | h x =>
    have h := invisible_inverse_series p a x.val x.property d bound
    have cancel (b c : Int) : b+c-b = c := by omega
    constructor <;> apply Quotient.sound
    · intro i j
      have e := h.2 i j
      rw [onePlus_product] at e
      simpa [onePlus,identity,scalarMatrix,matZero,cancel] using e
    · intro i j
      have e := h.1 i j
      rw [onePlus_product] at e
      simpa [onePlus,identity,scalarMatrix,matZero,cancel] using e

theorem reduce_preserves_operations (p : Int) (a : Fin n → Nat) (pos : ∀ i, 0<a i)
    (d : Nat) (x y : RingClass p a) :
    reduce p a pos (ringAdd p a x y) = ringAdd p (lower a) (reduce p a pos x) (reduce p a pos y) ∧
    reduce p a pos (ringMul p a x y) = ringMul p (lower a) (reduce p a pos x) (reduce p a pos y) ∧
    reduce p a pos (adjMul p a x y) = adjMul p (lower a) (reduce p a pos x) (reduce p a pos y) ∧
    reduce p a pos (adjInv p a d x) = adjInv p (lower a) d (reduce p a pos x) := by
  induction x using Quotient.inductionOn with
  | h x =>
    induction y using Quotient.inductionOn with
    | h y => exact ⟨rfl,rfl,rfl,rfl⟩
end Operations

#print axioms reduction_onto
#print axioms reduce_preserves_operations
#print axioms adj_inv_laws
#print axioms reduce_kernel
#print axioms kernel_is_terminal_image
#print axioms lie_center_reduces
#print axioms group_center_reduces
end SignalY.ExactTerminalReduction
