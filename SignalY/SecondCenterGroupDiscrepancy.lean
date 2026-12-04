import SignalY.SecondCenterMatrixReturns

namespace SignalY.SecondCenterGroupDiscrepancy
open SignalY.SecondCenterMatrixReturns

private def isum {α : Type} (l : List α) (f : α → Int) := (l.map f).sum

private theorem isum_add {α : Type} (l : List α) (f g : α → Int) :
    isum l (fun i => f i + g i) = isum l f + isum l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [isum, List.map_cons, List.sum_cons] at ih ⊢
    omega

private theorem isum_left {α : Type} (l : List α) (f : α → Int) (c : Int) :
    isum l (fun i => c*f i) = c*isum l f := by
  induction l with
  | nil => simp [isum]
  | cons x xs ih =>
    simp only [isum, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, Int.mul_add]

private theorem isum_right {α : Type} (l : List α) (f : α → Int) (c : Int) :
    isum l (fun i => f i*c) = isum l f*c := by
  simpa only [Int.mul_comm _ c] using isum_left l f c

private theorem isum_swap {α β : Type} (l : List α) (m : List β)
    (f : α → β → Int) :
    isum l (fun i => isum m (f i)) = isum m (fun j => isum l (fun i => f i j)) := by
  induction l with
  | nil =>
    change (0 : Int) = isum m (fun _ => 0)
    induction m with
    | nil => rfl
    | cons x xs ih => simpa [isum] using ih
  | cons x xs ih =>
    change isum m (f x) + isum xs (fun i => isum m (f i)) =
      isum m (fun j => f x j + isum xs (fun i => f i j))
    rw [ih, isum_add]

private theorem isum_dvd {α : Type} (l : List α) (d : Int) (f : α → Int)
    (h : ∀ i, d ∣ f i) : d ∣ isum l f := by
  induction l with
  | nil => exact Int.dvd_zero _
  | cons x xs ih => exact Int.dvd_add (h x) ih

def identity (n : Nat) : Matrix n := scalarMatrix 1

def matAdd {n : Nat} (A B : Matrix n) : Matrix n := fun r s => A r s+B r s
def matNeg {n : Nat} (A : Matrix n) : Matrix n := fun r s => -A r s
def matSub {n : Nat} (A B : Matrix n) : Matrix n := fun r s => A r s-B r s
def matZero (n : Nat) : Matrix n := fun _ _ => 0

theorem product_assoc {n : Nat} (A B C : Matrix n) :
    product (product A B) C = product A (product B C) := by
  funext r s
  let l := List.finRange n
  change isum l (fun k => isum l (fun j => A r j*B j k)*C k s) =
    isum l (fun j => A r j*isum l (fun k => B j k*C k s))
  calc
    _ = isum l (fun k => isum l (fun j => (A r j*B j k)*C k s)) := by
      simp only [isum_right]
    _ = isum l (fun j => isum l (fun k => (A r j*B j k)*C k s)) := isum_swap _ _ _
    _ = _ := by simp only [Int.mul_assoc, isum_left]

theorem mul_one {n : Nat} (X : Matrix n) : product X (identity n) = X := by
  funext r s
  simp [identity, product_scalar_right]

theorem one_mul {n : Nat} (X : Matrix n) : product (identity n) X = X := by
  funext r s
  simp [identity, product_scalar_left]

theorem onePlus_as_add {n : Nat} (X : Matrix n) :
    onePlus X = matAdd (identity n) X := by
  funext r s
  rfl

theorem product_add_left {n : Nat} (A B C : Matrix n) :
    product (matAdd A B) C = matAdd (product A C) (product B C) := by
  funext r s
  change isum _ (fun k => (A r k+B r k)*C k s) =
    isum _ (fun k => A r k*C k s) + isum _ (fun k => B r k*C k s)
  simp only [Int.add_mul, isum_add]

theorem product_add_right {n : Nat} (A B C : Matrix n) :
    product A (matAdd B C) = matAdd (product A B) (product A C) := by
  funext r s
  change isum _ (fun k => A r k*(B k s+C k s)) =
    isum _ (fun k => A r k*B k s) + isum _ (fun k => A r k*C k s)
  simp only [Int.mul_add, isum_add]

private theorem isum_neg {α : Type} (l : List α) (f : α → Int) :
    isum l (fun k => -f k) = -isum l f := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [isum, List.map_cons, List.sum_cons] at ih ⊢
    omega

theorem product_sub_left {n : Nat} (A B C : Matrix n) :
    product (matSub A B) C = matSub (product A C) (product B C) := by
  funext r s
  change isum _ (fun k => (A r k-B r k)*C k s) =
    isum _ (fun k => A r k*C k s) - isum _ (fun k => B r k*C k s)
  simp only [Int.sub_mul]
  simp only [Int.sub_eq_add_neg, isum_add, isum_neg]

theorem commutator_onePlus_expand {n : Nat} (N X : Matrix n) :
    commutator N X = matSub (product (onePlus N) (onePlus X))
      (product (onePlus X) (onePlus N)) := by
  rw [onePlus_as_add, onePlus_as_add]
  simp only [product_add_left, product_add_right, mul_one, one_mul]
  funext r s
  unfold commutator matSub matAdd
  omega

def ModCompatible {n : Nat} (p : Int) (a : Fin n → Nat) (X : Matrix n) : Prop :=
  ∀ r s, p^a r ∣ X r s*p^a s

def RowCongruent {n : Nat} (p : Int) (a : Fin n → Nat) (X Y : Matrix n) : Prop :=
  ∀ r s, p^a r ∣ X r s-Y r s

theorem row_refl {n : Nat} (p : Int) (a : Fin n → Nat) (X : Matrix n) :
    RowCongruent p a X X := by
  intro r s; simp

theorem row_symm {n : Nat} {p : Int} {a : Fin n → Nat} {X Y : Matrix n}
    (h : RowCongruent p a X Y) : RowCongruent p a Y X := by
  intro r s
  have he : Y r s-X r s = -(X r s-Y r s) := by omega
  rw [he,Int.dvd_neg]
  exact h r s

theorem row_trans {n : Nat} {p : Int} {a : Fin n → Nat} {X Y Z : Matrix n}
    (h : RowCongruent p a X Y) (h' : RowCongruent p a Y Z) :
    RowCongruent p a X Z := by
  intro r s
  have he : X r s-Z r s = (X r s-Y r s)+(Y r s-Z r s) := by omega
  rw [he]
  exact Int.dvd_add (h r s) (h' r s)

private theorem dvd_mul_of_dvd_factor {m a b q : Int} (ha : m ∣ a*q) (hb : q ∣ b) :
    m ∣ a*b := by
  obtain ⟨t,ht⟩ := hb
  rw [ht, ← Int.mul_assoc]
  exact Int.dvd_mul_of_dvd_left ha

private theorem isum_difference {α : Type} (l : List α) (f g : α → Int) :
    isum l f-isum l g = isum l (fun i => f i-g i) := by
  simp only [Int.sub_eq_add_neg, isum_add, isum_neg]

theorem row_mul_left {n : Nat} {p : Int} {a : Fin n → Nat} {X Y : Matrix n}
    (h : RowCongruent p a X Y) (B : Matrix n) :
    RowCongruent p a (product X B) (product Y B) := by
  intro r s
  change p^a r ∣ isum _ (fun i => X r i*B i s)-isum _ (fun i => Y r i*B i s)
  rw [isum_difference]
  apply isum_dvd
  intro i
  rw [← Int.sub_mul]
  exact Int.dvd_mul_of_dvd_left (h r i)

theorem row_mul_right {n : Nat} {p : Int} {a : Fin n → Nat} {X Y : Matrix n}
    (h : RowCongruent p a X Y) {B : Matrix n} (hb : ModCompatible p a B) :
    RowCongruent p a (product B X) (product B Y) := by
  intro r s
  change p^a r ∣ isum _ (fun i => B r i*X i s)-isum _ (fun i => B r i*Y i s)
  rw [isum_difference]
  apply isum_dvd
  intro i
  rw [← Int.mul_sub]
  exact dvd_mul_of_dvd_factor (hb r i) (h i s)

theorem mod_compatible_product {n : Nat} {p : Int} {a : Fin n → Nat} {X Y : Matrix n}
    (hx : ModCompatible p a X) (hy : ModCompatible p a Y) :
    ModCompatible p a (product X Y) := by
  intro r s
  change p^a r ∣ isum _ (fun i => X r i*Y i s)*p^a s
  rw [← isum_right]
  apply isum_dvd
  intro i
  rw [Int.mul_assoc]
  exact dvd_mul_of_dvd_factor (hx r i) (hy i s)

theorem invisible_mod_compatible {n : Nat} (p : Int) (a : Fin n → Nat) (X : Matrix n)
    (h : Allowed (InvisibleCoefficient p a) X) : ModCompatible p a X := by
  intro r s
  by_cases hs : a r ≤ a s
  · have he : a s = a r + (a s-a r) := by omega
    have heq : p^a s = p^a r*p^(a s-a r) :=
      (congrArg (fun k : Nat => p^k) he).trans (Int.pow_add _ _ _)
    refine ⟨X r s*p^(a s-a r), ?_⟩
    rw [heq]
    ac_rfl
  · obtain ⟨z,hz⟩ := h r s
    have he : (a r+1-a s)+a s = a r+1 := by omega
    refine ⟨p*z, ?_⟩
    rw [hz]
    calc
      _ = (p^(a r+1-a s)*p^a s)*z := by ac_rfl
      _ = _ := by rw [← Int.pow_add,he,Int.pow_succ,Int.mul_assoc]

theorem onePlus_mod_compatible {n : Nat} (p : Int) (a : Fin n → Nat) (X : Matrix n)
    (h : Allowed (InvisibleCoefficient p a) X) : ModCompatible p a (onePlus X) := by
  intro r s
  unfold onePlus
  rw [Int.add_mul]
  apply Int.dvd_add
  · by_cases he : r = s
    · subst s; simp
    · simp [he]
  · exact invisible_mod_compatible p a X h r s

theorem row_sub_same {n : Nat} {p : Int} {a : Fin n → Nat} {X Y : Matrix n}
    (h : RowCongruent p a X Y) (Z : Matrix n) :
    RowCongruent p a (matSub X Z) (matSub Y Z) := by
  intro r s
  change p^a r ∣ (X r s-Z r s)-(Y r s-Z r s)
  have he : (X r s-Z r s)-(Y r s-Z r s) = X r s-Y r s := by omega
  rw [he]
  exact h r s

def groupDiscrepancy {n : Nat} (g h gi hi : Matrix n) : Matrix n :=
  matSub (product (product (product g h) gi) hi) (identity n)

/-- For C = gh g⁻¹ h⁻¹ - I, prove C(hg) = gh-hg at the original
row residues. Inverse certificates are left inverses modulo those
residues; the exact order is hi*h, then gi*g. -/
theorem modular_group_discrepancy {n : Nat} (p : Int) (a : Fin n → Nat)
    (g h gi hi : Matrix n) (hg : ModCompatible p a g) (hh : ModCompatible p a h)
    (hgi : ModCompatible p a gi)
    (hig : RowCongruent p a (product gi g) (identity n))
    (hih : RowCongruent p a (product hi h) (identity n)) :
    RowCongruent p a (product (groupDiscrepancy g h gi hi) (product h g))
      (matSub (product g h) (product h g)) := by
  have hstep := row_mul_left hih g
  rw [one_mul] at hstep
  have hstep' := row_mul_right hstep (mod_compatible_product (mod_compatible_product hg hh) hgi)
  rw [product_assoc hi h g,
    ← product_assoc (product (product g h) gi) hi (product h g),
    product_assoc (product g h) gi g] at hstep'
  have hlast := row_mul_right hig (mod_compatible_product hg hh)
  rw [mul_one] at hlast
  unfold groupDiscrepancy
  rw [product_sub_left, one_mul]
  exact row_sub_same (row_trans hstep' hlast) _

theorem invisible_group_discrepancy {n : Nat} (p : Int) (a : Fin n → Nat)
    (N X Ni Xi : Matrix n)
    (hn : Allowed (InvisibleCoefficient p a) N)
    (hx : Allowed (InvisibleCoefficient p a) X)
    (hni : Allowed (InvisibleCoefficient p a) Ni)
    (hin : RowCongruent p a (product (onePlus Ni) (onePlus N)) (identity n))
    (hix : RowCongruent p a (product (onePlus Xi) (onePlus X)) (identity n)) :
    RowCongruent p a (product (groupDiscrepancy (onePlus N) (onePlus X)
      (onePlus Ni) (onePlus Xi)) (product (onePlus X) (onePlus N)))
      (commutator N X) := by
  rw [commutator_onePlus_expand]
  exact modular_group_discrepancy p a _ _ _ _
    (onePlus_mod_compatible p a N hn) (onePlus_mod_compatible p a X hx)
    (onePlus_mod_compatible p a Ni hni) hin hix

/-- A depth-d movement lowers the source order by d. -/
def LowersBy {n : Nat} (p : Int) (a : Fin n → Nat) (d : Nat) (X : Matrix n) : Prop :=
  ∀ r s, p^(a r+d-a s) ∣ X r s

private theorem pow_dvd_pow (p : Int) (d e : Nat) (h : d ≤ e) :
    p^d ∣ p^e := by
  refine ⟨p^(e-d), ?_⟩
  have he : e = d+(e-d) := by omega
  exact (congrArg (fun k : Nat => p^k) he).trans (Int.pow_add _ _ _)

theorem lowers_mul {n : Nat} (p : Int) (a : Fin n → Nat)
    (d e : Nat) (X Y : Matrix n)
    (hx : LowersBy p a d X) (hy : LowersBy p a e Y) :
    LowersBy p a (d+e) (product X Y) := by
  intro r s
  apply isum_dvd
  intro j
  have h : a r+(d+e)-a s ≤ (a r+d-a j)+(a j+e-a s) := by omega
  apply Int.dvd_trans (pow_dvd_pow p _ _ h)
  obtain ⟨u,hu⟩ := hx r j
  obtain ⟨v,hv⟩ := hy j s
  refine ⟨u*v, ?_⟩
  rw [hu,hv,Int.pow_add]
  ac_rfl

theorem lowers_identity {n : Nat} (p : Int) (a : Fin n → Nat) :
    LowersBy p a 0 (identity n) := by
  intro r s
  by_cases h : r = s
  · subst s; simp [identity,scalarMatrix]
  · simp [identity,scalarMatrix,h]

theorem lowers_add {n : Nat} {p : Int} {a : Fin n → Nat}
    {d : Nat} {X Y : Matrix n} (hx : LowersBy p a d X) (hy : LowersBy p a d Y) :
    LowersBy p a d (matAdd X Y) := fun r s => Int.dvd_add (hx r s) (hy r s)

theorem lowers_neg {n : Nat} {p : Int} {a : Fin n → Nat}
    {d : Nat} {X : Matrix n} (hx : LowersBy p a d X) :
    LowersBy p a d (matNeg X) := fun r s => Int.dvd_neg.mpr (hx r s)

theorem lowers_weaken {n : Nat} {p : Int} {a : Fin n → Nat}
    {d e : Nat} {X : Matrix n} (hle : e ≤ d) (hx : LowersBy p a d X) :
    LowersBy p a e X := by
  intro r s
  exact Int.dvd_trans (pow_dvd_pow p _ _ (by omega)) (hx r s)

def matPower {n : Nat} (Z : Matrix n) : Nat → Matrix n
  | 0 => identity n
  | d+1 => product Z (matPower Z d)

def geom {n : Nat} (Z : Matrix n) : Nat → Matrix n
  | 0 => matZero n
  | d+1 => matAdd (identity n) (product Z (geom Z d))

theorem lowers_power {n : Nat} (p : Int) (a : Fin n → Nat)
    (Z : Matrix n) (h : LowersBy p a 1 Z) (d : Nat) :
    LowersBy p a d (matPower Z d) := by
  induction d with
  | zero => exact lowers_identity p a
  | succ d ih =>
    simpa only [Nat.add_comm, Nat.add_one, matPower] using
      lowers_mul p a 1 d Z (matPower Z d) h ih

theorem power_row_zero {n : Nat} (p : Int) (a : Fin n → Nat)
    (Z : Matrix n) (h : LowersBy p a 1 Z) (d : Nat) (hm : ∀ j, a j ≤ d) :
    RowZero p a (matPower Z d) := by
  intro r s
  have he : a r ≤ a r+d-a s := by have hh := hm s; omega
  exact Int.dvd_trans (pow_dvd_pow p _ _ he) (lowers_power p a Z h d r s)

private theorem geom_lowers_zero {n : Nat} (p : Int) (a : Fin n → Nat)
    (Z : Matrix n) (h : LowersBy p a 1 Z) (d : Nat) :
    LowersBy p a 0 (geom Z d) := by
  induction d with
  | zero => intro r s; exact Int.dvd_zero _
  | succ d ih =>
    exact lowers_add (lowers_identity p a)
      (lowers_weaken (e := 0) (by omega) (lowers_mul p a 1 0 Z (geom Z d) h ih))

private theorem product_zero_left {n : Nat} (X : Matrix n) :
    product (matZero n) X = matZero n := by
  funext r s
  change isum (List.finRange n) (fun k => 0*X k s) = 0
  simp only [Int.zero_mul]
  generalize List.finRange n = l
  induction l with
  | nil => rfl
  | cons x xs ih => simpa [isum] using ih

private theorem product_zero_right {n : Nat} (X : Matrix n) :
    product X (matZero n) = matZero n := by
  funext r s
  change isum (List.finRange n) (fun k => X r k*0) = 0
  simp only [Int.mul_zero]
  generalize List.finRange n = l
  induction l with
  | nil => rfl
  | cons x xs ih => simpa [isum] using ih

theorem product_sub_right {n : Nat} (A B C : Matrix n) :
    product A (matSub B C) = matSub (product A B) (product A C) := by
  funext r s
  change isum _ (fun k => A r k*(B k s-C k s)) =
    isum _ (fun k => A r k*B k s) - isum _ (fun k => A r k*C k s)
  simp only [Int.mul_sub]
  exact (isum_difference _ _ _).symm

theorem geom_telescopes_left_inverse {n : Nat} (Z : Matrix n) (d : Nat) :
    product (geom Z d) (matSub (identity n) Z) =
      matSub (identity n) (matPower Z d) := by
  induction d with
  | zero =>
    change product (matZero n) _ = matSub (identity n) (identity n)
    rw [product_zero_left]
    funext r s
    simp [matZero,matSub]
  | succ d ih =>
    change product (matAdd (identity n) (product Z (geom Z d))) _ =
      matSub (identity n) (product Z (matPower Z d))
    rw [product_add_left, one_mul, product_assoc, ih, product_sub_right, mul_one]
    funext r s
    simp only [matSub, matAdd]
    omega

private theorem geom_commutes {n : Nat} (Z : Matrix n) (d : Nat) :
    product (geom Z d) Z = product Z (geom Z d) := by
  induction d with
  | zero => change product (matZero n) Z = product Z (matZero n); rw [product_zero_left,product_zero_right]
  | succ d ih =>
    change product (matAdd (identity n) (product Z (geom Z d))) Z =
      product Z (matAdd (identity n) (product Z (geom Z d)))
    rw [product_add_left, product_add_right, one_mul, mul_one, product_assoc, ih]

theorem geom_telescopes_right_inverse {n : Nat} (Z : Matrix n) (d : Nat) :
    product (matSub (identity n) Z) (geom Z d) =
      matSub (identity n) (matPower Z d) := by
  rw [← geom_telescopes_left_inverse]
  rw [product_sub_left, product_sub_right, one_mul, mul_one, geom_commutes]

def inverseCorrection {n : Nat} (X : Matrix n) (d : Nat) : Matrix n :=
  product (matNeg X) (geom (matNeg X) d)

theorem inverse_correction_allowed {n : Nat} (p : Int) (a : Fin n → Nat)
    (X : Matrix n) (h : Allowed (InvisibleCoefficient p a) X) (d : Nat) :
    Allowed (InvisibleCoefficient p a) (inverseCorrection X d) := by
  have hX : LowersBy p a 1 X := h
  have hn := lowers_neg hX
  exact lowers_mul p a 1 0 _ _ hn (geom_lowers_zero p a _ hn d)

theorem invisible_inverse_series {n : Nat} (p : Int) (a : Fin n → Nat)
    (X : Matrix n) (h : Allowed (InvisibleCoefficient p a) X)
    (d : Nat) (hm : ∀ j, a j ≤ d+1) :
    RowCongruent p a (product (onePlus (inverseCorrection X d)) (onePlus X)) (identity n) ∧
    RowCongruent p a (product (onePlus X) (onePlus (inverseCorrection X d))) (identity n) := by
  have hX : LowersBy p a 1 X := h
  have hz := power_row_zero p a _ (lowers_neg hX) (d+1) hm
  have hu : onePlus X = matSub (identity n) (matNeg X) := by
    funext r s
    simp [onePlus, identity, scalarMatrix, matSub, matNeg]
  have hc : onePlus (inverseCorrection X d) = geom (matNeg X) (d+1) :=
    onePlus_as_add _
  rw [hu,hc,geom_telescopes_left_inverse,geom_telescopes_right_inverse]
  constructor <;> intro r s <;>
    change p^a r ∣ identity n r s-matPower (matNeg X) (d+1) r s-identity n r s
  all_goals
    have he : identity n r s-matPower (matNeg X) (d+1) r s-identity n r s =
        -matPower (matNeg X) (d+1) r s := by omega
    rw [he,Int.dvd_neg]
    exact hz r s

theorem concrete_invisible_group_discrepancy {n : Nat} (p : Int) (a : Fin n → Nat)
    (N X : Matrix n)
    (hn : Allowed (InvisibleCoefficient p a) N)
    (hx : Allowed (InvisibleCoefficient p a) X)
    (d : Nat) (hm : ∀ j, a j ≤ d+1) :
    RowCongruent p a
      (product (groupDiscrepancy (onePlus N) (onePlus X)
        (onePlus (inverseCorrection N d)) (onePlus (inverseCorrection X d)))
        (product (onePlus X) (onePlus N)))
      (commutator N X) :=
  invisible_group_discrepancy p a N X _ _ hn hx (inverse_correction_allowed p a N hn d)
    (invisible_inverse_series p a N hn d hm).1 (invisible_inverse_series p a X hx d hm).1

def composeCorrection {n : Nat} (X Y : Matrix n) : Matrix n :=
  matAdd (matAdd X Y) (product X Y)

theorem onePlus_product {n : Nat} (X Y : Matrix n) :
    product (onePlus X) (onePlus Y) = onePlus (composeCorrection X Y) := by
  simp only [onePlus_as_add,product_add_left,product_add_right,mul_one,one_mul]
  funext r s
  simp only [matAdd,composeCorrection]
  omega

theorem compose_correction_allowed {n : Nat} (p : Int) (a : Fin n → Nat)
    (X Y : Matrix n)
    (hx : Allowed (InvisibleCoefficient p a) X)
    (hy : Allowed (InvisibleCoefficient p a) Y) :
    Allowed (InvisibleCoefficient p a) (composeCorrection X Y) := by
  have hX : LowersBy p a 1 X := hx
  have hY : LowersBy p a 1 Y := hy
  exact lowers_add (lowers_add hX hY)
    (lowers_weaken (e := 1) (by omega) (lowers_mul p a 1 1 X Y hX hY))

theorem concrete_discrepancy_allowed {n : Nat} (p : Int) (a : Fin n → Nat)
    (N X : Matrix n)
    (hn : Allowed (InvisibleCoefficient p a) N)
    (hx : Allowed (InvisibleCoefficient p a) X) (d : Nat) :
    Allowed (InvisibleCoefficient p a)
      (groupDiscrepancy (onePlus N) (onePlus X)
        (onePlus (inverseCorrection N d)) (onePlus (inverseCorrection X d))) := by
  let U := composeCorrection N X
  let V := composeCorrection U (inverseCorrection N d)
  let W := composeCorrection V (inverseCorrection X d)
  have hU : Allowed (InvisibleCoefficient p a) U := compose_correction_allowed p a N X hn hx
  have hV : Allowed (InvisibleCoefficient p a) V := compose_correction_allowed p a U _ hU
    (inverse_correction_allowed p a N hn d)
  have hW : Allowed (InvisibleCoefficient p a) W := compose_correction_allowed p a V _ hV
    (inverse_correction_allowed p a X hx d)
  have he : matSub (onePlus W) (identity n) = W := by
    rw [onePlus_as_add]
    funext r s
    simp only [matAdd,matSub]
    omega
  unfold groupDiscrepancy
  rw [onePlus_product, onePlus_product, onePlus_product]
  change Allowed (InvisibleCoefficient p a) (matSub (onePlus W) (identity n))
  rw [he]
  exact hW

/-- Turn a witnessed scalar-plus-annihilator decomposition of the
group discrepancy into the manuscript's coefficient equation (9). The
decomposition is an explicit premise, not a consequence asserted here. -/
theorem discrepancy_equation_nine {n : Nat} (p : Int) (a : Fin n → Nat)
    (N X H : Matrix n) (s : Int) (d : Nat)
    (hn : Allowed (InvisibleCoefficient p a) N)
    (hx : Allowed (InvisibleCoefficient p a) X)
    (hm : ∀ j, a j ≤ d+1)
    (hH : FullAnnihilator p a (InvisibleCoefficient p a) H)
    (hdec : RowCongruent p a
      (groupDiscrepancy (onePlus N) (onePlus X)
        (onePlus (inverseCorrection N d)) (onePlus (inverseCorrection X d)))
      (matAdd (scalarMatrix s) H)) :
    ∀ r v, p^a r ∣ commutator N X r v -
      (s*product (onePlus X) (onePlus N) r v + H r v) := by
  let Q := product (onePlus X) (onePlus N)
  have hmain := row_trans (row_symm (concrete_invisible_group_discrepancy p a N X hn hx d hm))
    (row_mul_left hdec Q)
  have htail : RowCongruent p a (product (matAdd (scalarMatrix s) H) Q)
      (fun r v => s*Q r v + H r v) := by
    let U := composeCorrection X N
    have hU : Allowed (InvisibleCoefficient p a) U := compose_correction_allowed p a X N hx hn
    have hq : Q = onePlus U := onePlus_product X N
    have hprod : product H Q = matAdd H (product H U) := by
      rw [hq,onePlus_as_add,product_add_right,mul_one]
    intro r v
    simp only [product_add_left, hprod, matAdd, product_scalar_left]
    change p^a r ∣ (s*Q r v+(H r v+product H U r v))-(s*Q r v+H r v)
    have he : (s*Q r v+(H r v+product H U r v))-(s*Q r v+H r v) =
        product H U r v := by omega
    rw [he]
    exact (hH U hU).1 r v
  exact row_trans hmain htail

#print axioms product_assoc
#print axioms row_mul_left
#print axioms row_mul_right
#print axioms onePlus_mod_compatible
#print axioms modular_group_discrepancy
#print axioms invisible_group_discrepancy
#print axioms power_row_zero
#print axioms invisible_inverse_series
#print axioms concrete_invisible_group_discrepancy
#print axioms concrete_discrepancy_allowed
#print axioms discrepancy_equation_nine
end SignalY.SecondCenterGroupDiscrepancy
